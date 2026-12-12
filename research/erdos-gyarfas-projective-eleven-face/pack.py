"""Pack generator JSON into small exact portable certificate shards."""
from pathlib import Path
import json,sys
x=json.load(sys.stdin)
r=sorted(x.keys())
for i in range(0,len(r),28):
    Path(f'CERT-{i//28:02d}.json').write_text("{\n"+",\n".join(
        json.dumps(k)+":"+json.dumps(x[k],separators=(',',':')) for k in r[i:i+28])+"\n}\n")
