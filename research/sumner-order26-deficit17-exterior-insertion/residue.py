from collections import Counter
from pathlib import Path
import json,sys
d=Path(sys.argv[1]);p4=d/'Peter-Sumner-D17-N26-HeavyPortal';p3=p4/'Peter-Sumner-D17-N26-HiddenPortal';p2=p3/'Peter-Sumner-D17-N26-HeadPair'
C=Counter(); x={}
for f in sorted((p2/'inputs').glob('GROUPS-H8-*.ndjson')):
    for i in map(json.loads,f.read_text().splitlines()):
        if i.get('result')=='open': x[i['index']]=i
for f,k in [(p2/'ACCEPTED.ndjson','closed'),(p3/'RESULTS.ndjson','pass'),(p4/'RESULTS.ndjson','pass')]:
    for i in map(json.loads,f.read_text().splitlines()): C[i['index']]+=i[k]
assert sum(int(i['w'])-C[j] for j,i in x.items())==181306533
D=set()
for f in (d/'FORWARD.ndjson',d/'HEAVY.ndjson'):
    for i in map(json.loads,f.read_text().splitlines()):
        j=i['index']; assert j not in D;D.add(j)
        assert i['target']<=int(x[j]['w'])-C[j]
        C[j]+=i['pass']
out=[]
for j,i in sorted(x.items()):
    raw=int(i['w']);cl=C[j];assert 0<=cl<=raw
    if cl<raw:out.append({'index':j,'shape':i['sh'],'profile':i['p'],'open':raw-cl})
assert sum(i['open'] for i in out)==143635360
if len(sys.argv)>2:Path(sys.argv[2]).write_text(''.join(json.dumps(r,sort_keys=True)+'\n' for r in out))
print('OVERALL OPEN',sum(i['open'] for i in out),'nonempty groups',len(out))
print('LARGEST REMAINING',[(r['index'],r['open'],r['shape']) for r in sorted(out,key=lambda u:-u['open'])[:12]])
