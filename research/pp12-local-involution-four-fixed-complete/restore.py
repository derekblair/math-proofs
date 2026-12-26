"""Reconstruct exact cold-replay inputs with no network dependency."""
import base64,gzip,hashlib,sys
from pathlib import Path
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
for name in ("pack0","pack5","remaining"):
 src=root/name
 out=dest/name
 out.mkdir(parents=True,exist_ok=False)
 manifest=(src/"SOURCE.sha256").read_bytes()
 for r in manifest.decode().splitlines():
  h,n=r.split(maxsplit=1);n=n.strip(" *")
  p=Path(n)
  assert not p.is_absolute() and ".." not in p.parts
  f=src/p
  if f.exists():data=f.read_bytes()
  else:
   cs=sorted((src/"DATA").glob(p.as_posix().replace("/", "_")+"-*.txt"))
   assert cs
   data=gzip.decompress(base64.b64decode(b"".join(q.read_bytes()for q in cs)))
  assert hashlib.sha256(data).hexdigest()==h,n
  q=out/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(data)
 (out/"SOURCE.sha256").write_bytes(manifest)
