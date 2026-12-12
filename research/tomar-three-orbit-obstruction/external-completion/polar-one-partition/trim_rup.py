"""Extract the backwards dependency cone of the empty RUP derivation."""
from pathlib import Path
src=Path('choose.cnf').read_text().splitlines()
p,cnf,n,m=src[0].split()
assert (p,cnf)==('p','cnf') and int(m)==len(src)-1
m=int(m); step={}
for line in Path('choose.lrat').read_text().splitlines():
 a=line.split()
 if a[1]=='d':continue
 i=int(a[0]); z=a.index('0',1)
 c=tuple(map(int,a[1:z])); h=tuple(map(int,a[z+1:-1]))
 assert i>m and all(0<t<i for t in h) and i not in step
 step[i]=(c,h)
end=next(i for i,(c,h) in step.items() if not c)
need=set(); todo=[end]
while todo:
 i=todo.pop()
 if i in need:continue
 need.add(i)
 if i>m:todo.extend(step[i][1])
idx={i:k for k,i in enumerate(sorted(need),1)}
orig=[i for i in sorted(need) if i<=m]
with open('small.cnf','w') as f:
 print('p cnf',n,len(orig),file=f)
 for i in orig: print(src[i],file=f)
with open('small.lrat','w') as f:
 for i in sorted(need):
  if i>m:
   c,h=step[i]
   print(idx[i],*c,0,*[idx[t] for t in h],0,file=f)
print('dependency cone',len(orig),'original clauses and',len(need)-len(orig),'RUP additions')
