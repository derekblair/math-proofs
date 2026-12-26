from pathlib import Path
import sys
from collections import Counter
def circuit(y):return (y<<1)|int(not y.bit_count()%2)
V=Counter(); seen=set()
for row in Path(sys.argv[1]).read_text().splitlines():
 s,w,k,*t=map(int,row.split())
 if s!=10:continue
 a,b,u,v=t[:4]
 A=circuit(a)|256;B=circuit(b)|512
 if (A|B)!=1023:continue
 C=tuple(sorted(c.bit_count() for c in (A,B,A^B)))
 if C==(4,6,10):continue
 assert C in [(4,8,8),(6,6,8)]
 line=(s,k,a,b,u,v)
 if line not in seen:print(*line);V[C]+=1
 seen.add(line)
assert len(seen)==29
print(dict(V),file=sys.stderr)
