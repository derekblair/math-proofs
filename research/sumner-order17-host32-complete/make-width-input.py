from pathlib import Path
import json,sys
for line in Path(sys.argv[1]).read_text().splitlines():
 x=json.loads(line); print(x['i'],x['m'])
