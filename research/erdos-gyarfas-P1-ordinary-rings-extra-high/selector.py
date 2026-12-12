from general import *
def M(h,ds):
 return {i:(d-h[i]-2,0,0,0,0)for i,d in ds.items()}
h,J=init(3)
for i in (0,2):
 C=filter_cycles(J,{i,1})
 R=[(d,e)for d,e in product(range(6,11),repeat=2)if cycles_fit(C,M(h,{i:d,1:e}))]
 assert R==[(7,10)]
 print('size-3 low-double / low-single pair',i,1,R)
h,J=init(2)
for slots in ((0,1,2),(1,2,3)):
 C=filter_cycles(J,set(slots))
 R=[N for N in product(*(range(6,12)if i==0 else range(6,10)for i in slots))
    if cycles_fit(C,M(h,dict(zip(slots,N))))]
 assert not R
 print('size-2 one-good-double and no-good-singles',slots,len(R))
C=filter_cycles(J,{0,1,2,3})
R=[(a,b,c,d)for a,b,c,d in product(range(6,12),range(6,11),range(6,11),range(6,11))
   if (b==10)+(c==10)<2 and cycles_fit(C,M(h,{0:a,1:b,2:c,3:d}))]
assert not R
print('size-2 both doubles ineligible and at most one good single',len(R))
# For an ordinary d10 donor a separate five-attachment claim.
for a in range(4):
 b=5-a
 l=10+2*a+3*b
 assert l+5<=32<=l+10
print('ordinary degree-10 five-attachment C32 check passes')
