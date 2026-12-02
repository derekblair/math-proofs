from sparse import *
import sys
def main(k,cap=300000):
 C=Counter(); reps=0; seen=set()
 for c in combinations(S,k):
  t=sum(1<<i for i in c)
  if t in seen:continue
  seen.update(mapped(t,z) for z in maps); reps+=1
  checks=[]
  for a,b in combinations(c,2):
   if max((a&~b).bit_count(),(b&~a).bit_count())<=1:
    checks.append((sum(1<<j for j in S if j&(a&~b) and not j&b),sum(1<<j for j in S if j&(b&~a) and not j&a)))
  for m in families(c):
   msize=m.bit_count()
   if msize<k:continue
   if any((m&a).bit_count()<2 and (m&b).bit_count()<2 for a,b in checks):continue
   C[msize]+=1
   if sum(C.values())<=cap:
    print(t,m,flush=False)
 print(k,reps,dict(sorted(C.items())),sum(C.values()),file=sys.stderr)
main(int(sys.argv[1]))
