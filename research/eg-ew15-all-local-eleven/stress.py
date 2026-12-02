"""Optional cold stress test after the validated full table is available."""
from pathlib import Path
from itertools import accumulate
from contextlib import redirect_stderr
import ast,io,sys,subprocess
def counters(s):
 out=[]
 for l in s.splitlines():
  if l.startswith('('):
   D=ast.literal_eval(l[l.index('{'):l.index('}')+1])
   out.append(tuple(D[k] for k in ('nodes','quotient nodes','learned')))
 assert len(out)==1,s
 return out[0]
o=subprocess.run([sys.executable,'smart11.py','0','1','333'],text=True,capture_output=True,check=True)
assert o.stdout=='' and o.stderr.splitlines()[-1]=='# 333 0'
assert counters(o.stderr)==(2007,1982354,1270)
print('ordinary 333',*counters(o.stderr),flush=True)
from smart_wild import models,setup
i,j=9,1
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[88]))
B=tuple(accumulate((0,)+G[:-1]))
assert G[i]==5 and G[j]==1 and B[j]==(B[i]+2+15)%30
P=setup(G,j);assert P
_,T=P
E=((15+(B[i]+1)%15,15+(B[i]+4)%15),)
s=io.StringIO()
with redirect_stderr(s):
 assert list(models(G,T,j,i,E))==[]
assert counters(s.getvalue())==(594,231303,392)
print('one exception 88 (9,1)',*counters(s.getvalue()))
