from pathlib import Path
import json
def data(f):
 lines=[json.loads(x) for x in Path(f).read_text().splitlines()]
 return {x['index']:x for x in lines[:-1]},lines[-1]
A,a=data('ORIGINAL4-AFTER-H8.log')
B,b=data('ORIGINAL4-NEWQUEUE-AFTER-H8.log')
C,c=data('QIN-WEAK2-AFTER-H8.log')
assert a['gainOriginal4']==15738276
assert set(A)==set(B)==set(C)
q17={x['index'] for x in map(json.loads,Path('QUEUE-FULL17.log').read_text().splitlines()) if 'index' in x}
k=('accepted','queue','extra','longgain','original4')
g={}
for i,x in A.items():
 if x['shape']=='16' and i not in q17:
  d=sum(B[i][z]-x[z] for z in k);assert d>=0
  if d:g[i]=d
assert g=={9:7359200}
assert c['gainWeak2']==11200784 and C[9]['weak2']==11200784
assert 197330090-a['gainOriginal4']-sum(g.values())-c['gainWeak2']==163031830
print('ACTUAL-HOST49-SOLE16-EXACT-LEAF-AND-QIN-163031830-PARTIAL-PASS')
