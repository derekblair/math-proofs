from id30 import *
SE={Bs.index(b) for _,b,_,_ in groups}; seen=set(); total=Counter()
for raw,b,w,S in sorted(groups):
 j=Bs.index(b)
 if j not in SE:continue
 mapsB=[m for m in maps if bv(m,b)==b]; assert len(mapsB)*w==4
 Q={}; count=Counter()
 for P in placements(b,sum(t)):
  d,*_,k,z=P
  if d==(3,2,2):continue
  U=list(expand(P,b,7));assert len(U)==z
  for A,X,Y in U:
   count['raw']+=factorial(k); X0=tuple(bits(X))
   F={tuple(sorted(tuple(sorted(e)) for e in zip(X0,V))) for V in permutations(bits(Y)) if all((a^v).bit_count()==1 for a,v in zip(X0,V))}
   G=list(pm(7,X,Y));assert len(G)==len(F) and {tuple(sorted(x)) for x in G}==F
   for V in F:
    C=tuple(sorted(A+V));assert len(C)==len(set(C))==9 and C not in Q
    deg=Counter(x for e in C for x in e);assert sum(1<<x for x,v in deg.items() if v%2)==b
    nn=Counter((x^y).bit_length()-1 for x,y in C)
    if tuple(nn[i]%2 for i in range(7))!=t:stage='parity'
    else:
     J={(v,i,h) for i in range(7) for h in range(i+1,7) for v in range(128) if not v&(1<<i|1<<h) and sum(tuple(sorted(e)) in C for e in ((v,v^1<<i),(v,v^1<<h),(v^1<<i,v^1<<i^1<<h),(v^1<<h,v^1<<i^1<<h)))%2}
     assert J==D(C)
     stage,R=pilot.qs(C)
     u=(32-len(J))//2
     b0=[nn[i]+sum(i in ij for _,*ij in J) for i in range(7)]
     assert sum(b0)==9+2*len(J)
     if len(J)%2 or u<0:assert stage=='coface' or stage=='multiplicity'
     else:
      low=[max(0,(9-x)//2) for x in b0]
      if max(low)>u or sum(low)>2*u:
       assert stage in ('axis count','axis parity','multiplicity')
     if max(nn.values())>4 or sum(x==4 for x in nn.values())>1:assert stage=='multiplicity' and not R
     elif len(J)%2 or len(J)>32:assert stage=='coface' and not R
     else:raise AssertionError("unexpected coface survivor")
     if R:stage='u'+str(u)
    Q[C]=stage;count[stage]+=1
 assert count['raw']==raw
 I=set(Q)
 while I:
  C=min(I);O={ev(m,C) for m in mapsB};assert O<=I and {Q[V] for V in O}=={Q[C]};I-=O
  print('orbit',j,len(O),Q[C],C)
 print('rep',j,'lift',w,'distinct',len(Q),'counts',sorted(count.items()))
 for n,k in count.items():total[n]+=k*w
 seen.add(j)
assert seen==SE
assert total=={"raw":12336,"coface":100}
print('lifted totals',sorted(total.items()))
