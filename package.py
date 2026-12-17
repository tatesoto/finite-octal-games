"""Build a release from the research manifest and explicit repository files."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parent
name = "finite-octal-games"
files = [
    "LICENSE", "LICENSES/CC-BY-4.0.txt", "LICENSES/MIT.txt",
    "LICENSES/CC0-1.0.txt",
    ".gitattributes", ".gitignore", "Makefile", "README.md", "README.ja.md",
    "VERIFICATION.md", "papers.bib", "verify.py", "package.py", "SHA256SUMS",
]
papers = {"one-splitting-digit", "rank-two-periodicity", "logarithmic-growth",
          "linear-growth-132", "fixed-game-exptime"}
contents = {p: (root / p).read_bytes() for p in files}
for line in contents["SHA256SUMS"].decode().splitlines():
    digest, path = line.split("  ", 1)
    if Path(path).parts[0] not in papers or ".." in Path(path).parts:
        raise SystemExit(f"Invalid research path: {path}")
    data = (root / path).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Research file changed: {path}")
    contents[path] = data

archive = root / "dist" / f"{name}.zip"
archive.parent.mkdir(exist_ok=True)
with ZipFile(archive, "w") as out:
    for path, data in sorted(contents.items()):
        info = ZipInfo(f"{name}/{path}", (2026, 12, 15, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        out.writestr(info, data, compress_type=ZIP_DEFLATED)
checksum = f"{sha256(archive.read_bytes()).hexdigest()}  {archive.name}\n"
archive.with_suffix(".zip.sha256").write_bytes(checksum.encode())
print(checksum, end="")
