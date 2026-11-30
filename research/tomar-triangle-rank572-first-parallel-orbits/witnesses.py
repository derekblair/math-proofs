import json
from pathlib import Path
for f in ['ORBIT-SCAN.log','SCAN2.log']:
 d=json.loads(Path(f).read_text());assert d['status']=='abstract-witness'
 h=d['hit'];assert h['thirdFixed'] is None and h['thirdSingleton'] is None and len(h['choice'])==8 and len(h['lines'])==56
 print(json.dumps(dict(i=0,status='exterior',lines=h['lines']),separators=(',',':')))
