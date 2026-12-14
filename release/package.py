"""Rebuild a release from its clean Git tag with Python 3.10 or newer."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
TENSOR = "arithmetic-tensor-geometry"
REPO = "https://github.com/alirezmota-zo/zohre-identity"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT).decode().rstrip("\n")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verified_files(base):
    manifest = base / "SHA256SUMS"
    sources = {manifest}
    for line in manifest.read_text().splitlines():
        expected, filename = line.split("  ", 1)
        path = base / filename
        if (not path.resolve().is_relative_to(base) or path.is_symlink()
                or path in sources or digest(path) != expected):
            raise ValueError(filename)
        sources.add(path)
    tracked = {ROOT / name for name in git("ls-files", "-z").split("\0") if name}
    if base == ROOT:
        tracked = {p for p in tracked if not p.is_relative_to(ROOT / TENSOR)}
    else:
        tracked = {p for p in tracked if p.is_relative_to(base)}
    if tracked != sources:
        raise ValueError(f"Manifest and Git differ at {tracked ^ sources}")
    return sources


def bundle(base, sources, output):
    with ZipFile(output, "x") as archive:
        for path in sorted(sources, key=lambda p: p.as_posix()):
            name = output.stem + "/" + path.relative_to(base).as_posix()
            entry = ZipInfo(name, (2026, 12, 15, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if path.stat().st_mode & 0o111 else 0o100644) << 16
            archive.writestr(entry, path.read_bytes())
    with ZipFile(output) as archive:
        if archive.testzip() is not None:
            raise ValueError(output)


def build(branch, out):
    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("Use a clean checkout of the release commit")
    tensor = branch == TENSOR
    base = ROOT / TENSOR if tensor else ROOT
    sources = verified_files(base)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if tensor:
        tag = "tensor-v1.0.0"
        papers = base / "paper"
        archive = "Tensor-Verification-v1.0.0.zip"
        extra = [papers / "Papers.bib", base / "Tensor-Papers-v1.0.0.pdf",
                 base / "verification.txt", base / "tests.txt", base / "replay.txt",
                 base / "verify-binary.txt", base / "verify-capacity.txt"]
    else:
        tag = "v1.4.0"
        papers = base / "papers"
        archive = "Zohre-Verification-v1.4.0.zip"
        extra = [base / "CITATION.bib", base / "Zohre-Papers-v1.4.0.pdf",
                 base / "Zohre-Reader-v1.4.0.html"]
        subprocess.run([sys.executable, ROOT / "photon/package.py"], check=True)
        photon = ROOT / "Photon-Verification-v1.4.0.zip"
        shutil.copyfile(photon, out / photon.name)
    pdfs = [p for p in sources if p.parent == papers and p.suffix == ".pdf"]
    if len(pdfs) != 5 or len({digest(p) for p in pdfs}) != 5:
        raise ValueError("Expected five distinct individual PDFs")
    for path in pdfs + extra:
        if path not in sources:
            raise ValueError(path)
        shutil.copyfile(path, out / path.name)
    shutil.copyfile(base / "SHA256SUMS", out / "SOURCE-SHA256SUMS")
    bundle(base, sources, out / archive)
    provenance = {
        "repository": REPO, "branch": branch, "tag": tag,
        "commit": git("rev-parse", "HEAD"), "tree": git("rev-parse", "HEAD^{tree}"),
        "parents": [line[7:] for line in git("cat-file", "-p", "HEAD").split("\n\n", 1)[0].splitlines()
                    if line.startswith("parent ")],
        "source_directory": base.relative_to(ROOT).as_posix(),
        "source_manifest_sha256": digest(base / "SHA256SUMS"),
        "verification_archive": archive,
        "individual_pdfs": sorted(p.name for p in pdfs),
    }
    (out / "PROVENANCE.json").write_text(json.dumps(provenance, indent=2) + "\n")
    checksums = "".join(f"{digest(p)}  {p.name}\n" for p in sorted(out.iterdir()))
    (out / "SHA256SUMS").write_text(checksums)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("branch", choices=["main", TENSOR])
    parser.add_argument("output", type=Path, help="New directory for the release assets")
    args = parser.parse_args()
    build(args.branch, args.output)
