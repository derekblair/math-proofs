"""Raw case data for the D20 H14 solver-free replays."""
from pathlib import Path
import json,gzip,base64,hashlib
HERE=Path(__file__).resolve().parent
B=json.loads((HERE/'local-data.json').read_bytes())
J={int(r):v for r,v in B['charts'].items()}
links=B['marked8']
raw=gzip.decompress(base64.b64decode((HERE/'h14-certs.json.gz.base64').read_bytes()))
assert hashlib.sha256(raw).hexdigest()=='227da4f2d08e4d19347af4b7b35ee83ea054a90e1c7c2b8b7b2cb9cfa761392b'
payload=json.loads(raw)
