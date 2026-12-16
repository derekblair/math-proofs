"""Exact fixed-auxiliary lift search; all masks, projective up to recoloring."""
import argparse,itertools,json
from collections import Counter
from functools import lru_cache
from signature import Fixed,read,bit,lowbits
PG=[v for v in itertools.product(range(3),repeat=3) if next((x for x in v if x),0)==1]
LINE=[{i for i,p in enumerate(PG)if not sum(x*y for x,y in zip(p,l))%3} for l in PG]
FULL=(1<<27)-1
AUTO=[list(set(LINE[j]) for j in ids)for ids in itertools.permutations(range(13),4)]
def chart(M):
 return tuple(sorted(sum(bit(j)for j,m in enumerate(M) if i in m) for i in range(13)))
GOOD={chart(M)for M in AUTO}

def target_masks(P,M,sts,k):
  G=range(13)
  for m in itertools.combinations(G,4):
   a=set(m)
   if any(len(a&b)!=1 for b in M):continue
   if len(M)==3 and chart((*M,a)) not in GOOD:continue
   yield a

def solve_new(F,B,m):
 U=set(i for j,C in enumerate(B) if j not in m for i in C)
 forb=F.same[:]
 for C in B:
  n=sum(bit(x)for x in C)
  for x in C:forb[x]|=n
 def go(Q,P,R):
  if not P:
   yield tuple(sorted(R));return
  can=min((F.P[p]&Q for p in lowbits(P)),key=int.bit_count)
  for a in lowbits(can):
   yield from go(Q&~forb[a],P^F.TM[a],(*R,a))
 C=list(go(sum(bit(x)for x in U),FULL,()))
 return C,list(F.split(U,C))
def compatible(A,B):
 return all(len(set(a)&set(b))<=1 for a in A for b in B)
def run(path,maxfix=3,minfix=2,resolve_cap=None):
 W,T,A,B=read(path)
 assert len(A)==3
 for k in range(maxfix,minfix-1,-1):
  for sub in itertools.combinations(range(3),k):
   C=[A[i]for i in sub]
   F=Fixed(T,C)
   regs=[]
   for s,R in sorted(F.sigs.items()):
    X=F.classes(R);Y=list(F.split(R,X)); regs.append(Y)
    assert Y
   total=0; resolutions=0; trans=0; masks=0; second_extensions=0; miss_counter=Counter()
   for rows in itertools.product(*regs):
    if resolve_cap is not None and total>=resolve_cap:break
    total+=1
    B1=sum(rows,())
    sigs=[F.tags[R[0]]for R in B1]
    M=[{j for j,t in enumerate(sigs)if i not in t}for i in range(k)]
    new=[]
    for m in target_masks(B1,M,T,k):
     X,Y=solve_new(F,B1,m)
     trans+=len(X);masks+=1
     if not Y:continue
     resolutions+=len(Y)
     miss_counter[len(X),len(Y)]+=1
     if k==3:
      print('FOUR',sub,m,B1,Y[0],flush=True);return (B1,C+[Y[0]])
     for a,R in new:
      if len(a&m)==1 and chart((*M,a,m)) in GOOD:
       for U in R:
        for V in Y:
         if compatible(U,V):
          print('FOUR',sub,a,m,B1,U,V,flush=True);return(B1,C+[U,V])
     new.append((m,Y))
   print('fixed',sub,'total bases',total,'masks',masks,'classes',trans,'new line resolutions',resolutions,'live masks',dict(miss_counter),'capped',resolve_cap is not None,flush=True)
 return None
if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument("fixture",nargs="?",default="THREE-WITNESS.json")
 parser.add_argument("--minfixed",type=int,default=2)
 parser.add_argument("--maxfixed",type=int,default=3)
 parser.add_argument("--cap",type=int)
 a=parser.parse_args();run(a.fixture,a.maxfixed,a.minfixed,a.cap)
