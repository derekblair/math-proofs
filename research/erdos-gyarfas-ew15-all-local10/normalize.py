from pathlib import Path
import ast
from collections import Counter
import sys
def counts(f):
 n=Counter()
 for l in Path(f).read_text().splitlines():
  if l.startswith('('):
   d=ast.literal_eval(l[l.index('{'):l.index('}')+1])
   n.update({a:d.get(b,0) for a,b in [('nodes','nodes'),('quotients','quotient nodes'),('learned','learned')]})
  elif l.startswith('#'):
   assert l.split()[-1]=='0'
   n['scopes']+=1
 return n
for prefix in sys.argv[1:]:
 C=Counter()
 for j in range(3):
  assert Path(f'{prefix}{j}.log').read_bytes()==b''
  C.update(counts(f'{prefix}{j}.stats'))
  if prefix=='many':
   for l in Path(f'{prefix}{j}.stats').read_text().splitlines():
    if l.startswith('#branch'):
     W=ast.literal_eval(l.split(' ',2)[2].rsplit(' ',1)[0])
     C[f'{len(W)}-exception scopes']+=1
 print(prefix,*sorted(C.items()))
