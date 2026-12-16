#!/usr/bin/env python3
"""Replay this source-only Lean supplement."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os, re, shutil, subprocess, sys, time

here = Path(__file__).resolve().parent
exp = {}
base = here / "base"
if sha256((base / "SHA256SUMS").read_bytes()).hexdigest() != "689d93952071ed8e40923867d1c6939202b5fccb13f1e9b1162abbd7d3243fde":
    raise SystemExit("Digest mismatch: base/SHA256SUMS")
for root in [base, here]:
  for row in (root / "SHA256SUMS").read_text(encoding="ascii").splitlines():
    digest, fn = row.split("  ", 1)
    if not re.fullmatch(r"[A-Za-z0-9_.-]+",fn) or fn in exp and fn.endswith(".lean"):
        raise SystemExit("Invalid manifest entry")
    if sha256((root / fn).read_bytes()).hexdigest() != digest:
        raise SystemExit("Digest mismatch: " + fn)
    if fn.endswith(".lean"):
        exp[fn] = (digest, root)
for fn, (digest, root) in exp.items():
    if sha256((root / fn).read_bytes()).hexdigest() != digest:
        raise SystemExit("Digest mismatch: " + fn)
engine = shutil.which(os.environ.get("LEAN", "lean"))
if engine is None:
    raise SystemExit("Set LEAN to the path of Lean 4.36.0.")
engine = str(Path(engine).absolute())
sources = {Path(fn).stem: root/fn for fn, (_,root) in exp.items()}
if set(sources.values()) != set(here.glob("*.lean")) | set(base.glob("*.lean")):
    raise SystemExit("Unlisted Lean source")
ax = ""
if not {"Verify.lean", *(p.name for p in sources.values())} <= set(exp):
    raise SystemExit("Missing source digest")
graph = {}
for mod, src in sources.items():
    text = src.read_text(encoding="utf-8")
    if re.search(r"^\s*(?:unsafe |axiom |#eval |#run )|\b(?:sorry|admit|native_decide)\b",text,re.M):
        raise SystemExit("Forbidden source token: " + src.name)
    graph[mod] = set(re.findall(r"^import (\w+)",text,re.M)) - {"Std","Init","Lean"}
with TemporaryDirectory(prefix="fixed-octal-multi-") as out:
    env = dict(os.environ,LEAN_PATH=out)
    d = Path(out)
    for p in [*sources.values(), here / "lean-toolchain"]:
        shutil.copyfile(p,d / p.name)
    ver = subprocess.check_output([engine,"--version"],cwd=out,env=env,text=True).strip()
    if "version 4.36.0," not in ver:
        raise SystemExit("Unexpected Lean version: " + ver)
    print(ver,flush=True)
    tasks, done = {}, set()
    with ThreadPoolExecutor(max_workers=max(1,int(os.environ.get("LEAN_JOBS","2")))) as pool:
        while graph or tasks:
            for mod,deps in list(graph.items()):
                if deps <= done:
                    cmd = [engine,"-j1","-DwarningAsError=true","-o",mod+".olean",mod+".lean"]
                    tasks[mod] = pool.submit(subprocess.run,cmd,cwd=out,env=env,
                                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                    del graph[mod]
            if not tasks:
                raise SystemExit("Unresolved dependencies")
            for mod, task in list(tasks.items()):
                if task.done():
                    check = task.result()
                    if check.returncode:
                        sys.exit(check.stdout)
                    if mod in {"Verify","MultiAudit"}:
                        ax += check.stdout + "\n"
                    elif check.stdout.strip():
                        print(check.stdout,flush=True)
                    done.add(mod)
                    del tasks[mod]
                    print("OK "+mod,flush=True)
            time.sleep(0.02)
    seen = dict(re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",ax,re.M))
    cmds = set(re.findall(r"^#print axioms ([\w.'₀-₉]+)\s*$",(d/"Verify.lean").read_text()+"\n"+(d/"MultiAudit.lean").read_text(),re.M))
    if set(seen) != cmds:
        raise SystemExit("Axiom report mismatch: "+str(set(seen)^cmds))
    for report, axiom_list in seen.items():
        bad = set(s.strip() for s in axiom_list.split(",") if s.strip())-{"propext","Classical.choice","Quot.sound"}
        if bad:
            raise SystemExit(f"Forbidden axioms in {report}: {bad}")
    print(ax,end="")
    print(f"PASS {len(done)} Lean sources; {len(seen)} axiom reports.",flush=True)
