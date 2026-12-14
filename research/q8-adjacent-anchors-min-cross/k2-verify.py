exec(open('k2-gen.py').read())
def getmask(line):
 nums=list(map(int,line.split()));assert nums[0]==len(nums)-1
 return sum(1<<i for i in nums[1:])
mins=set(getmask(l) for l in open('k2.out'))
assert Counter(w.bit_count() for w in mins)=={1:1,4:20,5:20,6:444}
comb={0}; todo=[0]
while todo:
 w=todo.pop()
 for t in mins:
  if not w&t and w.bit_count()+t.bit_count()<=7 and w|t not in comb:
   comb.add(w|t);todo.append(w|t)
exact=sorted(w for w in comb if w.bit_count()==7)
assert len(exact)==444
print('k2 complete overlap supports',len(exact))
maskV=[sum(1<<i for i,f in enumerate(ds) if v in verts(f)) for v in range(128)]
maskOV=[sum(1<<i for i,f in enumerate(os) if v in verts(f)) for v in range(128)]
from collections import Counter
stat=Counter(); soln=[]
for w in exact:
 rows0=[(m&((1<<len(ds))-1),((m>>len(ds))&w).bit_count()%2) for m in ms]
 q0=tuple(i for i in range(len(os)) if w>>i&1)
 for a in range(128):
  P=ball(a)^ball(0);rhs=[int(v in P)^((w&maskOV[v]).bit_count()%2) for v in range(128)]
  sol=linear(rows0+list(zip(maskV,rhs)),len(D))
  if sol:
   free,f=sol; assert len(free)<=16
   for t in range(1<<len(free)):
    u=f(sum(1<<i for j,i in enumerate(free) if t>>j&1));cnt=u.bit_count()+7
    stat[len(free),a.bit_count(),cnt]+=1
    soln.append((a,w,u))
print('k2 with parity',len(soln),stat)
assert not soln
