from model import *
A,S,P,R=classify()
for lab,(t,_,_,_,_) in enumerate(R):
    print(lab,*(u for i in t for e in bits(A[i])for u in E[e]))
