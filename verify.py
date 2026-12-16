"""Run the finite checks for the collection without third-party packages."""
import argparse
import difflib
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent


def run(directory, *args, capture=False):
    print(directory.relative_to(root), *args, flush=True)
    return subprocess.run(
        [sys.executable, "-E", "-B", "-u", *args], cwd=directory, check=True,
        stdout=subprocess.PIPE if capture else None, text=True, encoding="utf-8",
    ).stdout


def check_output(anc, commands):
    expected = (anc / "expected.txt").read_text(encoding="utf-8")
    actual = "".join(run(anc, *command, capture=True) for command in commands)
    if actual != expected:
        sys.exit("".join(difflib.unified_diff(
            expected.splitlines(True), actual.splitlines(True), "expected.txt", "actual",
        )))


def main():
    if sys.version_info < (3, 10):
        sys.exit("Python 3.10+ required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="larger heaps and circuit size 17")
    args = parser.parse_args()
    first = root / "logarithmic-growth"
    for name in ("game286.octal", "game466.octal"):
        if (first / "formal" / name).read_bytes() != (first / "en/anc" / name).read_bytes():
            sys.exit(f"Different codes in formal and en/anc for {name}")
    sources = ["en/main.tex", "ja/main.tex"]
    run(first, "en/anc/verify_pair.py", *sources)
    flags = ["--extended"] if args.extended else []
    run(first, "en/anc/verify_codes.py", *flags, *sources)

    anc = root / "one-splitting-digit/en/anc"
    run(anc, "examples.py")
    check_output(anc, [
        ("kernel.py", "15"), ("timing.py",), ("check_addresses.py", "15"),
    ])
    for size, subdir in [(132, "formal"), (350, "independent")]:
        folder = root / "linear-growth-132"
        if size == 350:
            folder = folder / "g350"
        name = f"linear{size}.octal"
        if (folder / name).read_bytes().strip() != (folder / subdir / name).read_bytes().strip():
            sys.exit(f"Different codes for game {size}")
    for script in ("verify.py", "check_blocks.py", "check_dyadic.py"):
        run(root / "rank-two-periodicity", script)
    arithmetic = root / "linear-growth-132"
    for script, log in [
        ("verify.py", "verification.log"),
        ("independent/verify_family.py", "independent/run.log"),
        ("independent/verify_affine.py", "independent/affine.log"),
    ]:
        path = arithmetic / script
        actual = run(path.parent, path.name, capture=True)
        if actual != (arithmetic / log).read_text(encoding="utf-8"):
            sys.exit(f"Output differs from {log} for {script}")
    run(root / "linear-growth-132/g350", "verify.py")
    run(root / "linear-growth-132/g350/independent", "verify350.py")
    check_output(root / "fixed-game-exptime/en/anc", [
        ("kernel.py",), ("audit_edits.py",), ("binary_checks.py",),
    ])
    if args.extended:
        for script in ("kernel.py", "check_addresses.py"):
            output = run(anc, script, "17", capture=True)
            digests = re.findall(r"\b[0-9a-f]{64}\b", output)
            if digests != ["472b365c784fe7c17dd12d20e1ca2e9adfad52f0aadacc5a11778ba1de582f83"]:
                sys.exit(f"Unexpected columns at size 17 in {script}")
        print("Size 17: both column hashes agree")
    print("PASS: finite checks. Lean replay is separate.")


if __name__ == "__main__":
    main()
