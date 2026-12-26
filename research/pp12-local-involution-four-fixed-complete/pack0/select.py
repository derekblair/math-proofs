import sys
N=34042
bounds=[0,978,5850,11118,13234,23458,34042]
L=open(sys.argv[1]).read().splitlines()
assert len(L)==N
for lab in range(6):
    assert all(L[t].split(' ',1)[0]==str(lab)for t in range(bounds[lab],bounds[lab+1]))
if sys.argv[2]=='pilot':
    D=48;inds=[a+((2*i+1)*(b-a))//(2*D)for a,b in zip(bounds,bounds[1:])for i in range(D)]
else:
    lo,hi=map(int,sys.argv[2:4]);assert 0<=lo<hi<=N;inds=range(lo,hi)
for i in inds:print(i,L[i])
