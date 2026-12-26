import base64
import hashlib
import io
import subprocess
import tarfile
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
payload = base64.b64decode(b"".join(b"".join(p.read_bytes().split()) for p in sorted((root / "DATA").glob("archive-*.txt"))), validate=True)
expected = (root / "ARCHIVE.sha256").read_text().split()[0]
if hashlib.sha256(payload).hexdigest() != expected:
    raise SystemExit("Compact archive checksum mismatch")
with tempfile.TemporaryDirectory(prefix="sumner-b15-host28-") as path:
    scratch = Path(path)
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as archive:
        seen = set()
        for item in archive.getmembers():
            name = Path(item.name)
            if not item.isfile() or name.is_absolute() or ".." in name.parts or name in seen:
                raise SystemExit(f"Unexpected archive member: {item.name}")
            seen.add(name)
            output = scratch / name
            output.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(item) as source:
                output.write_bytes(source.read())
    for name in ("PROOF.md", "DEPENDENCIES.md", "README.md"):
        if (root / name).read_bytes() != (scratch / name).read_bytes():
            raise SystemExit(f"Publication text differs: {name}")
    subprocess.run(["bash", str(root / "rebuild.sh")], cwd=scratch, check=True)
