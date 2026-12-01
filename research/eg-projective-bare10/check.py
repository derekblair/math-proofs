import base64
import gzip
import hashlib
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
basis = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root.parent / "eg-crossing-hall-dual-cut"
payload = gzip.decompress(base64.b64decode(b"".join(b"".join(p.read_bytes().split()) for p in sorted(root.glob("PROJECTIVE-data-*.txt"))), validate=True))
if hashlib.sha256(payload).hexdigest() != (root / "CERTIFICATE.sha256").read_text().split()[0]:
    raise SystemExit("Projective certificate checksum mismatch")
with tempfile.TemporaryDirectory(prefix="eg-projective-") as scratch:
    scratch = Path(scratch)
    for line in (root / "BASIS.sha256").read_text().splitlines():
        sha, name = line.split()
        p = basis / name
        if hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Pinned basis mismatch: {name}")
        shutil.copyfile(p, scratch / name)
    for name in ("rp_fixed.py", "verify-projective.py"):
        shutil.copyfile(root / name, scratch / name)
    (scratch / "PROJECTIVE.json").write_bytes(payload)
    replay = subprocess.run([sys.executable, str(scratch / "verify-projective.py")], cwd=scratch, check=True, stdout=subprocess.PIPE).stdout
    if replay != (root / "PROJECTIVE.log").read_bytes():
        raise SystemExit("Projective verifier output differs")
    sys.stdout.buffer.write(replay)
print("EG-PROJECTIVE-BARE10-PASS")
