from pathlib import Path
from catalog import main
import json

def adapted(path, audit=False):
 s=Path(path).read_text()
 if audit:
    s=s.replace('((x^z)>>1)*k','(x^z)*k').replace('for p in B if R','for p in range(4) if R')
    s=s.replace('z^=(v[p]^v[p+1])>>1','z^=(v[p]^v[p+1])')
    s=s.replace('for i,j in product(B,repeat=2) if L','for i,j in product(range(4),repeat=2) if L')
 else:
    s=s.replace('((c^b)>>1)*x','(c^b)*x').replace('for p in B:\n      if','for p in range(4):\n      if').replace('for i,j in product(B,repeat=2):\n      if','for i,j in product(range(4),repeat=2):\n      if')
 return s

def printcat(data,path):
 with open(path,'w') as f:
  for fam in data:
   for L in fam:
    print(len(L),file=f)
    for a,b in L:print(*a,*b,file=f)
if __name__=='__main__':
 printcat(main(),'CAT.txt')
 src={}
 exec(adapted('catalog.py'),src)
 printcat(src['main'](),'CAT-full.txt')
 Path('audit-full.py').write_text(adapted('audit_catalog.py',audit=True))
