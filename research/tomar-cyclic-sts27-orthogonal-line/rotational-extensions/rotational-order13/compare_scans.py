from collections import Counter
from pathlib import Path
import sys,json
C=Path(sys.argv[1]).read_text().splitlines();P=Path(sys.argv[2]).read_text().splitlines()
def name(p):return Path(p).name
l={name(x): (int(n),int(m),int(h),int(mx))
   for x,tag,n,m,h,p,q,mx,t in (s.split() for s in C if ' result ' in s)}
r={name(x):(int(p),int(m),int(h),int(mx)) for x,p,m,mx,h in (s.split()for s in P if s.endswith(tuple('0123456789')) and s.split()[0].endswith('.sts'))}
assert l==r and len(l)==657
assert sum(x[1]for x in l.values())==345 and sum(x[2]for x in l.values())==5
E=json.loads(Path(sys.argv[3]).read_text())
C0={(name(x),int(m),int(t),tag)for x,tag,m,t,*_ in (s.split() for s in C if ' BLOCKED ' in s or ' POSITIVE ' in s)}
assert C0=={(t['f'],t['mask'],t['count'],t['status'])for t in E}
B={(name(x),int(m),int(k),int(rem))for x,tag,m,c,k,rem in (s.split()for s in C if ' BLOCKED ' in s)}
assert B=={(t['f'],t['mask'],t['block'],t['uncovered'])for t in E if t['status']=='BLOCKED'}
assert sum('POSITIVE 177 648 component0 9' in s for s in C)==1
print('PASS both independent searches agree on all 657 sets of statistics and the five terminal masks')
