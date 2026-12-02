from peel_spectra import profiles
from gap_union5 import cut
from cap5 import cap,matrices

if __name__=='__main__':
 R=sorted(tuple(v-2 for v in T) for T in profiles(2))
 assert len(R)==5575
 A=[S for S in R if S[-1]+1<=cap(S)]
 K=[S for S in A if S[-1]+1<=cut(S)]
 assert (len(A),len(K))==(419,223)
 highs=[]
 for S in K:
  M=matrices(tuple(sorted(S[-1]-x for x in S)),5)
  if M:highs.append((S,M))
 assert highs==[((2,7,20,29,32),[(3,12,25,30,3,12,25,3,12,3)])]
 # For the sole matrix the largest contact span must cover the whole route (>=32).
 # The 4-point equal max on ordered contacts 0,1,2,3 and 1,2,3,4
 # forces the two middle gaps 12-3=9. The separations 0->3 and 1->4
 # need >=25+2, hence both outer gaps are >=9, impossible in L=32.
 assert (25+2-2*(12-3))*2 > 32-2*(12-3)
 for S in sorted(K,key=lambda V:(V[-1],V)):
  print(*S)
