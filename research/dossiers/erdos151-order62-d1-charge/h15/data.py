from pathlib import Path
import json
D = Path(__file__).resolve().parent
J = json.loads((D/'charts.json').read_bytes())
links = json.loads((D.parent/'local-data.json').read_bytes())['marked8']

import gzip,base64,hashlib
from functools import cache
@cache
def rays():
    b=gzip.decompress(base64.b64decode((D/"ray-data.json.gz.base64").read_bytes()))
    assert hashlib.sha256(b).hexdigest()=="84f37636d00dc3e986f35454e79c0f76a45d82aad4681d80fbbccd9e7bc01d5f"
    return json.loads(b)
