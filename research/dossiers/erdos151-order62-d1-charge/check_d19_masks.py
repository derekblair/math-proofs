"""Complete projected H11/H12/H13 capacity certificate checks."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from fractions import Fraction
from d19_data import OLD_ROWS,payload
from check_d19_star import rooted,costD19
def model(S,L,feature):
 P={u:rooted(S[u].bit_count()) for u in range(9) if not L[u]}
 R=[(u,m) for u,p in P.items() for m in sorted({m for _,q in p for m in q})]
 ix={v:i+10 for i,v in enumerate(R)}
 B=[1 if u in P else 7-S[u].bit_count()+L[u] for u in range(9)]+[18]+[0]*len(R)
 C=[];c=[]
 for k in range(4):
  for V in combinations(range(9),k):
   if k==3 and all(not L[u] for u in V) and not any(S[u]>>v&1 for u,v in combinations(V,2)):continue
   M=[(u,sum(1<<j for j,v in enumerate(x for x in range(9) if S[u]>>x&1) if v in V)) for u in V if u in P]
   if any(a not in ix for a in M):continue
   C.append({9:1}|{ix[a]:1 for a in M}|{u:1 for u in V if u not in P});c.append(0)
 for u,p in P.items():
  for k,v in p:
   C.append({u:1,**{ix[u,m]:-n for m,n in Counter(v).items()}});c.append(feature(S,L,u,k,v))
 return C,B,c
def short_cost(S,L,u,k,M):
    d=S[u].bit_count()
    a=any(L[v] and S[u]>>v&1 for v in range(9))
    base={(0,4),(1,4),(3,3),(4,2)}
    current=base|{(0,2),(1,3),(3,2),(4,3)}
    if (k,d) in base or (not a and (k,d) in current):return 2
    if not a and k==5 and d==3 and sum(v.bit_count() for v in M)==5:return 1
    return 0
def main():
    total=Counter();failing=[]
    for bank,depths in [('short',(0,1)),('middle',(2,))]:
      M={(r,tuple(L)):(kind,c) for r,L,kind,c in payload[bank]}
      assert len(M)==len(payload[bank])
      seen=set()
      for r,S in sorted(OLD_ROWS.items()):
       for depth in depths:
        for D in combinations_with_replacement(range(9),depth):
          L=tuple(D.count(u) for u in range(9));Key=(r,L)
          assert Key in M;seen.add(Key);k,Y=M[Key]
          V,b,c=model(S,L,short_cost if bank=="short" else (lambda S,L,u,i,p:costD19(S,D,u,i,p)))
          if k=='infeas':
            if Y=='empty':assert any(not rooted(S[u].bit_count()) for u in range(9) if u not in D)
            else:
                z=list(map(Fraction,Y));assert len(z)==len(b)
                assert sum(x*y for x,y in zip(z,b))<0
                assert all(sum(z[i]*x for i,x in q.items())>=0 for q in V)
            total[bank,'empty or infeasible']+=1
            continue
          assert k!='weak'
          z=list(map(Fraction,Y));assert len(z)==len(b)
          assert all(sum(z[i]*x for i,x in q.items())<=y for q,y in zip(V,c))
          amount=sum(x*y for x,y in zip(z,b))
          if bank=='short':assert amount>=2
          else:assert amount==Fraction(k)
          if bank=='middle' and amount<4:
            failing.append(Key);total[bank,'weak']+=1
          else: total[bank,'pays']+=1
      assert seen==set(M)
    assert len(failing)==83
    print(dict(total))
if __name__=='__main__':main()
