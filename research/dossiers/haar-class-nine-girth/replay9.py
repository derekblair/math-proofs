"""Literal integer Magnus replay (independent of the C++ search arrays)."""
from collections import defaultdict
A = "010120121201202102121020"
B = "010102102012010120121020"
EXPECTED = "201212012021021210210102102012010120201202102121021012012102101021020120"

def magnus(word, depth):
    out = {"": 1}
    for index, port in enumerate(word):
        if port == "0": continue
        inv = index % 2
        ans = defaultdict(int)
        for u, coeff in out.items():
            for k in range(min(1, depth-len(u))+1 if not inv else depth-len(u)+1):
                ans[u+port*k] += coeff*(-1)**(k*inv)
        out = {u:v for u,v in ans.items() if v != 0}
    return out

def reduce(w):
    out=[]
    for a in w:
        if out and a==out[-1]: out.pop()
        else: out.append(a)
    i,j=0,len(out)
    while i+1<j and out[i]==out[j-1]:
        i+=1
        j-=1
    return ''.join(out[i:j])

if __name__=="__main__":
    P,Q=magnus(A,5),magnus(B,5)
    assert min(len(u) for u in P if u)==min(len(u) for u in Q if u)==5
    assert P!={"":1} and Q!={"":1}
    C=reduce(A+B+A[::-1]+B[::-1])
    assert C==EXPECTED and len(C)==72 and all(a!=b for a,b in zip(C,C[1:]+C[:1]))
    Z=magnus(C,10)
    assert min(len(u) for u in Z if u)==10
    print("PASS",len(A),len(B),len(C),"degree-10 terms",len(Z)-1,"first",sorted((u,c) for u,c in Z.items() if u)[0])
