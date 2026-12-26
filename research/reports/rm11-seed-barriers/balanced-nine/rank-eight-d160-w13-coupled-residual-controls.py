from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path
p=Path(__file__).parent
rng=Random(1487559)
for name,s in [('rank-eight-d160-w13-coupled-nine-residual.py',9),('rank-eight-d160-w13-no-nine-ten-residual.py',10)]:
 with redirect_stdout(StringIO()):v=run_path(str(p/name))
 X,M,feasible=v['X'],v.get('mat',v.get('M')),v['feasible']
 if s==9:nine=v["impossible"]
 nrows=5 if s==9 else 4
 ncols=4
 for t in range(400):
  out=Counter(rng.choices(range(len(X)),k=127))
  T=tuple(sum(c*out[i] for i,c in enumerate(row)) for row in M)
  R=T[:nrows];S=T[nrows:nrows+ncols]
  if s==9:F=(T[-5]+1,)+T[-4:]
  else:F=(0,T[-4]+1)+T[-3:]
  result=feasible(R,S,F)
  assert result is not None if s==9 else result
 print(s,'400 random exact compatible column systems accepted')
B=(0,1,2,4,8,16,32,64)
def rel(x):
 return (x<<1)|int(not x.bit_count()%2)
def W(S):
 return Counter(min(k,len(S)-k) for d in range(1,128) if
                (k:=sum((d&x).bit_count()%2 for x in S))>0)
N={4:(5,16,40,66),6:(3,18,46,60),8:(1,28,28,70)}
for w in range(128):
 if w in B:continue
 wgt=rel(w).bit_count()+1;h=W(B+(w,))
 assert tuple(h[i] for i in range(1,5))==N[wgt]
print('120 direct nine-site normalized supports match the circuit census')
V={(4,6,10):(21,0,106,0),(4,8,8):(17,24,46,40),(6,6,8):(13,32,50,32)}
N=Counter()
for u,w in combinations((x for x in range(128) if x not in B),2):
 a=rel(u)|256;b=rel(w)|512
 if a|b!=1023:continue
 key=tuple(sorted([a.bit_count(),b.bit_count(),(a^b).bit_count()]))
 h=W(B+(u,w))
 assert tuple(h[i] for i in range(2,6))==V[key]
 N[key]+=1
assert len(N)==3
print('direct ten-site normalized no-coloop supports',sum(N.values()),N)
with redirect_stdout(StringIO()):
 line=run_path(str(p/'rank-eight-d160-w13-deficient-line.py'))['B']
assert len(nine)==3
assert all(z==1 or V not in line for V,z in nine)
print('all three profiles without a full-rank nine-side circuit are excluded by the deficient-line test')
