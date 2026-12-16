#!/usr/bin/env python3
"""Source-only verification. Requires standard Python >=3.9 and Lean 4.36.0."""
import os, pathlib, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
binary = os.environ.get('LEAN','lean')
version = subprocess.check_output([binary,'--version'],text=True).strip()
print(version,flush=True)
if 'version 4.36.0,' not in version:
    raise SystemExit('Expected Lean 4.36.0')
mods = {}
def discover(name):
    if name in mods:return
    path=Path(name+'.lean')
    src=path.read_text(encoding='utf-8')
    deps=[x for x in re.findall(r'^import (\w+)',src,re.M) if x not in ('Std','Lean','Init')]
    for d in deps: discover(d)
    mods[name]=deps
discover('Verify')
if set(mods)!={p.stem for p in Path('.').glob('*.lean')}:
    raise SystemExit('Unexpected source outside dependency closure')
nworkers=max(1,int(os.environ.get('LEAN_JOBS','2')))
with tempfile.TemporaryDirectory(prefix='outcome-') as out:
    os.environ['LEAN_PATH']=out
    def run(m):
        flags=[binary,'-j1','-DwarningAsError=true','-o',os.path.join(out,m+'.olean'),m+'.lean']
        pr=subprocess.run(flags,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if pr.returncode!=0:
            print(pr.stdout,flush=True)
            raise RuntimeError('Check failed: '+m)
        if m!='Verify' and pr.stdout.strip():
            print(pr.stdout,flush=True)
        return pr.stdout
    jobs={};done=set();todo=list(mods)
    with ThreadPoolExecutor(max_workers=nworkers) as pool:
        while todo or jobs:
            for m in list(jobs):
                f=jobs[m]
                if f.done():
                    s=f.result();done.add(m);del jobs[m]
                    print('OK',m,flush=True)
                    if m=='Verify':audit=s
            for m in list(todo):
                if done.issuperset(mods[m]):
                    jobs[m]=pool.submit(run,m);todo.remove(m)
            time.sleep(.03)
print(audit,flush=True)
count=Path('Verify.lean').read_text().count('#print axioms ')
rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',audit)
nclear=audit.count('does not depend on any axioms')
if len(rows)+nclear!=count:raise SystemExit(f'Expected {count} axiom reports, got {len(rows)}+{nclear}')
for row in rows:
    bad=set(x.strip() for x in row.split(','))-{'propext','Classical.choice','Quot.sound'}
    if bad:raise SystemExit(f'Nonstandard axioms: {bad}')
print(f'PASS {len(mods)} source files, {count} axiom checks.')

