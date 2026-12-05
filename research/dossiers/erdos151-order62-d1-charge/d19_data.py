"""Solver-free shared D19 data."""
from pathlib import Path
import json,gzip,base64,hashlib
HERE=Path(__file__).resolve().parent
B=json.loads((HERE/'local-data.json').read_bytes())
J={int(r):v for r,v in B['charts'].items()}
links=B['marked8']
raw=gzip.decompress(base64.b64decode((HERE/'d19-certs.json.gz.base64').read_bytes()))
assert hashlib.sha256(raw).hexdigest()=='4993ec18f43099c16f6c21c45b498f8bf2b01c53d3d31b72576e4699cbd07664'
payload=json.loads(raw)
OLD_ROWS={int(r):tuple(s) for r,s in payload['old_rows'].items()}
