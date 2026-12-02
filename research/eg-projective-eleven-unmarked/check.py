import base64
import hashlib
import io
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
payload = base64.b64decode(b"".join(b"".join(p.read_bytes().split()) for p in sorted((root / "DATA").glob("archive-*.txt"))), validate=True)
expected = (root / "ARCHIVE.sha256").read_text().split()[0]
if hashlib.sha256(payload).hexdigest() != expected:
    raise SystemExit("Packed archive checksum mismatch")
with tempfile.TemporaryDirectory(prefix="eg-projective-u11-") as loc:
    loc = Path(loc)
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:gz") as archive:
        seen = set()
        for item in archive.getmembers():
            path = Path(item.name)
            if not item.isfile() or path.is_absolute() or ".." in path.parts or path in seen:
                raise SystemExit(f"Unexpected archive member: {item.name}")
            seen.add(path)
            output = loc / path
            output.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(item) as stream:
                output.write_bytes(stream.read())
    for name in ("README.md",):
        if (root / name).read_bytes() != (loc / name).read_bytes():
            raise SystemExit(f"Publication text differs from archive: {name}")
    subprocess.run(["sha256sum", "-c", "SOURCE.sha256"], cwd=loc, check=True)
    for name in ("sfree", "internal"):
        output = subprocess.run([sys.executable, f"verify-{name}.py"], cwd=loc, check=True, stdout=subprocess.PIPE).stdout
        if output != (loc / f"{name.upper()}.log").read_bytes():
            raise SystemExit(f"Exact replay differs: {name}")
        sys.stdout.buffer.write(output)
print("EG-PROJECTIVE-U11-SELF-CONTAINED-PASS")
