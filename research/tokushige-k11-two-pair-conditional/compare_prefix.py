from pathlib import Path
import json,sys
b=Path(sys.argv[1])
r=[l.split('\t') for l in (b/'independent-results.tsv').read_text().splitlines()[1:]]
js=[json.loads(l) for l in (b/'INDEPENDENT-COLD.log').read_text().splitlines()[:-1]]
pp=[l.split('\t') for l in (b/'FIRST-TWO-SCOPE.log').read_text().splitlines()]
assert len(r)==len(js)==len(pp)==6
for (q,s,k,n,a),x,y in zip(r,js,pp):
  assert (q,s,int(k),int(n),int(a))==(','.join(map(str,x['shape'])),','.join(map(str,x['sizes'])),x['need'],x['total'],x['yes'])
  assert [q,s,k,n,a]==[y[0],y[2],y[3],y[4],y[5]]
print('independent prefix counts agree (six cases)')
