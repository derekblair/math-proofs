"""Create the residual one-atom boundary inputs in normalized five-mark coordinates."""
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path
import io
import sys
assert len(sys.argv)==2
with redirect_stdout(io.StringIO()):
 S=run_path(str(Path(__file__).with_name("three_shared.py")))
assert len(S['bad'])==20
for f,c in S['bad']:
 b=[0]*4
 for x in f:
  y=[x&3,x>>2,1^(x&3)^(x>>2),0]
  p=sum((a>>1)<<i for i,a in enumerate(y))
  v=sum((a&1)<<i for i,a in enumerate(y))
  j=16*p+v
  b[j>>6]|=1<<(j&63)
 print(*[f'{i:x}' for i in b],''.join(map(str,c)))
