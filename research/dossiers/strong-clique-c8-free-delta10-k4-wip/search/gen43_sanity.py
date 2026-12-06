from gen43 import *
r=json.load(open('ext43.json'))
st=[(n,F,b) for n,F,_,b in r if b and F==[[1,2],[1,3],[2,3]]]
c=sum(1 for n,F,b in st for m in b if check([tuple(e) for e in F],m,*QD[n]) is None)
print('star via gen43 closed',c,'of',sum(len(b) for *_,b in st))
import random
random.seed(1)
for n,F,_,b in r[:233:20]:
    q,cq=QD[n]
    for low in ([1,1,1,1],[3,3,3,3],[4,4,4,4],[5,5,5,5]):
        w=check([tuple(e) for e in F],low,q,cq)
        print(n,F,low,'CLOSED' if w is None else 'open')
