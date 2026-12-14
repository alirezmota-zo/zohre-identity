"""Rebuild the revised verification ZIP from the checked-in manifest.

Run this file from an unmodified working revision using Python 3.10+.
Only the manifest entries and the manifest itself are written.
"""
import hashlib
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_STORED

base = Path(__file__).resolve().parent
source = base.parent
manifest = base / "SHA256SUMS"
name = "Photon-Verification-revised"
output = source / (name + ".zip")
entries = {manifest: manifest.read_bytes()}
for line in entries[manifest].decode().splitlines():
    expected, item = line.split("  ", 1)
    path = (base / item).resolve()
    if not path.is_relative_to(source) or path in entries:
        raise ValueError(item)
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(item)
    entries[path] = data

with ZipFile(output, "w", compression=ZIP_STORED) as archive:
    for path, data in sorted(entries.items(), key=lambda pair: pair[0].as_posix()):
        entry = ZipInfo(name + "/" + path.relative_to(source).as_posix(), (2026, 12, 15, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = (0o100755 if path.suffix == ".sh" else 0o100644) << 16
        archive.writestr(entry, data)
print(hashlib.sha256(output.read_bytes()).hexdigest(), output.name, sep="  ")

