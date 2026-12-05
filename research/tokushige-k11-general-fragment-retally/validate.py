from pathlib import Path
import sys
b,inp,base,split,C,pol,tri,first,mix,sg,third,opp,cross,frag,post=map(Path,sys.argv[1:])
R={q:int(w) for q,w in map(str.split,base.read_text().splitlines())}
fine={tuple(map(int,l.split(','))) for l in C.read_text().splitlines()}
remaining=R.copy()
for l in split.read_text().splitlines():
 a=l.split()
 if a[0] in ('one','23'):remaining[a[1]]=0
for d,f in ((pol,'ONE-POSITIVE.tsv'),(pol,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(mix,'SIGNED-COLD.log'),(sg,'COLD.log'),(cross,'CROSS-COLD.log')):
 for l in (d/f).read_text().splitlines():remaining[l.split()[0]]=0
oldpairs={}
for l in (opp/'TWO-EXACT-SCOPE.log').read_text().splitlines():
 q,w,p,k,N,A,L,F,*_=l.split()
 oldpairs[q]=(p,k,F)
 if remaining[q]:remaining[q]-=int(F)
for l in (opp/'OPPOSITE-EXACT-SCOPE.log').read_text().splitlines():
 a=l.split()
 if remaining[a[0]]:remaining[a[0]]-=int(a[7])
for _d,_f,_i in ((frag,'COVERAGE.tsv',4),(post,'shared.log',4),(post,'resweep.log',5),(post,'orth.log',4),(post,'multi.log',4)):
 for l in (_d/_f).read_text().splitlines():
  a=l.split(); remaining[a[0]]-=int(a[_i])
assert min(remaining.values())>=0 and sum(remaining.values())==324765
seen=set();out={}
for mode in ('pair','fresh'):
 n=0;some=0;full=0;total=0
 for text,log in zip((inp/(mode+'.tsv')).read_text().splitlines(),(b/(mode+'.log')).read_text().splitlines(),strict=True):
  q,r,p,k,F,ps=text.split()
  a=log.split()
  assert [q,r,F]==[a[0],a[1],a[4]] and int(a[2])-int(a[3])==int(r)==R[q] and q not in seen
  if mode=='pair':
   assert oldpairs[q]==(p,k,F) and remaining[q]==int(r)-int(F)
  else:
   assert F=='0' and remaining[q]==int(r)
  n+=1
  a,z,w=int(a[5]),int(a[6]),remaining[q]
  assert 0<=a<=w
  s=list(map(int,q.split(',')));P=list(map(lambda x:tuple(map(int,x.split(','))),ps.split(';')))
  assert len(P)==z==len(set(P))
  for i,j,u,v,k,l,o,t in P:
   assert i!=j and k!=l and min(i,j,k,l)>=0 and max(i,j,k,l)<len(s)
   assert 1<=u<=2 and 1<=o<=2 and v>=u and t>=o
   y=s.copy();y[i]-=u;y[j]-=v;y[k]-=o;y[l]-=t;y.extend((u+v,o+t))
   assert min(y)>=0 and tuple(sorted(x for x in y if x)) in fine
  total+=a;some+=a>0;full+=a==w;seen.add(q)
  remaining[q]-=a
 out[mode]=total
 print(mode,n,some,full,total,sep='\t')
assert out==dict(pair=126576,fresh=19845)
assert sum(remaining.values())==178344
print('new',sum(out.values()),'coverage lower',118030185-sum(remaining.values()),'uncertified upper',sum(remaining.values()))
for q,w in sorted(remaining.items(),key=lambda a:(-a[1],a[0])):
 if w:print(q,w,sep='\t',file=sys.stderr)
