from itertools import combinations, permutations
from collections import Counter,defaultdict
tapes=[
'10101201210102102012102101020120',
'0101012010201212',
'0101201210102102',
'0101012012102012']
def shift(A,x,y,k=1):
    return Counter({(a+x,b+y,j):k*n for (a,b,j),n in A.items()})
def minus(A,B):
    C=A.copy();C.subtract(B);return C
def key(A):
    return tuple(sorted((k,v) for k,v in A.items() if v))
def trace(w):
    x=y=0
    P=Counter()
    ans=[(0,x,y,P)]
    for i,k in enumerate(w):
        if k==0:pass
        elif i%2==0:
            a,b=(1,0) if k==1 else (0,1)
            P=shift(P,a,b);P[(0,0,k)]+=1;x+=a;y+=b
        else:
            a,b=(-1,0) if k==1 else (0,-1)
            P=P.copy();P[(0,0,k)]-=1;P=shift(P,a,b);x+=a;y+=b
        ans.append(((i+1)%2,x,y,P))
    return ans
