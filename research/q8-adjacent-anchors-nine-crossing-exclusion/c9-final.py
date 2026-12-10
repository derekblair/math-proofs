exec(open('min-cross-closed.py').read())
exec(open('c9-scout.py').read())
from subprocess import run
allH=sorted(allH)
repair_target=sorted([edge(0,2),edge(0,128),edge(128,130),edge(0,32),edge(32,33),edge(33,97),edge(97,65),edge(65,64),edge(64,0)])
def cob(E):
 S=set()
 for e in E:S^=bounds(e)
 return S
def external_supports(ds,os,limit):
 ix={s:i for i,s in enumerate(ds+os)}
 ms=[sum(1<<ix[s] for s in H) for H in allH]
 piv={};outs=set()
 for m in ms:
  while m and (m&-m).bit_length()-1<len(ds):
   p=(m&-m).bit_length()-1
   if p in piv:m^=piv[p]
   else:piv[p]=m;break
  else:
   if m:outs.add(m>>len(ds))
 lines=[f'{len(os)} {len(outs)}']
 for m in sorted(outs):
  ls=[i for i in range(len(os)) if m>>i&1]
  lines.append(' '.join(map(str,[len(ls)]+ls)))
 rr=run(['./c9-code',str(limit)],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
 print(rr.stderr.strip())
 mins={sum(1<<int(i) for i in l.split()[1:]) for l in rr.stdout.splitlines()}
 comb={0};todo=[0]
 while todo:
  w=todo.pop()
  for t in mins:
   if not w&t and w.bit_count()+t.bit_count()<=limit and w|t not in comb:
    comb.add(w|t);todo.append(w|t)
 return ms,sorted(w for w in comb if w.bit_count()==limit)
assert [sum(1 for _ in rep),sum(x[2] for x in rep)]==[3,420]
out=[]
for C,sz,orb in rep:
 D=cob(C);ds=sorted(D);os=sorted(set(sq)-D)
 K=set(C)^{edge(0,1<<j) for j in range(7)};assert len(K)==6
 limit=(32-len(D))//2
 ms,exact=external_supports(ds,os,limit)
 maskV=[sum(1<<i for i,f in enumerate(ds) if v in verts(f)) for v in range(128)]
 maskOV=[sum(1<<i for i,f in enumerate(os) if v in verts(f)) for v in range(128)]
 tally=Counter()
 for w in exact:
  rows0=[(m&((1<<len(ds))-1),((m>>len(ds))&w).bit_count()%2) for m in ms]
  for a in range(128):
   P=ball(a)^ball(0);rhs=[int(v in P)^((w&maskOV[v]).bit_count()%2) for v in range(128)]
   sol=linear(rows0+list(zip(maskV,rhs)),len(D))
   if not sol:continue
   free,f=sol
   for b in range(1<<len(free)):
    u=f(sum(1<<v for j,v in enumerate(free) if b>>j&1))
    F0={os[j] for j in range(len(os)) if w>>j&1}|{ds[j] for j in range(len(D)) if u>>j&1}
    if sz==28:
     As=[set(U) for U in combinations(sorted(K),3) if cob(U)==F0]
    else:
     e=edge(0,a)
     assert a in [2,4,8,16]
     As=[T for T in [{e},{e}^K] if cob(T)==F0]
    assert len(As)==1
    A=As[0]; B=A^K
    # Independently check every projected cocycle, crossing squares, and repair boundary.
    assert cob(A)==F0 and cob(B)==F0^D
    assert A^B^{edge(0,1<<j) for j in range(7)}==set(C)
    R=A|{edge(0,128)}|{edge(x+128,y+128) for x,y in B}
    odd=set()
    for x,y in R:odd^={x,y}
    assert odd=={a,a+128}
    if len(R)==9:
     swap_a=a!=2
     def g(x):
      if swap_a and bool(x&a)!=bool(x&2):x^=a|2
      if len(A)<len(B):x^=128
      return x
     assert sorted(edge(g(x),g(y)) for x,y in R)==repair_target
    tally[len(R)]+=1
 out.append((sz,orb,len(exact),dict(tally)))
assert out==[(28,105,1,{7:2}),(24,105,45,{9:8}),(28,210,1,{})]
print('c9 exact state/repair tally:',out)
