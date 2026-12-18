"""Three independent fully expanded hue-plan examples on the ordered path."""
from orbit_audit import graph
import json

def sample(which):
    G=graph(which)
    R=({0,2,4} if not which&2 else set())
    F=R if R else {1,4}
    def full(H):
        V={0}
        for (a,b),h in zip(G,H):
            z=((h<<(2*a))^(h<<(2*b)))&255
            V.update(z^q for q in tuple(V))
        return len(V)==256
    def choose(i=0,x=1,D=(),r=0):
        if i==6:
            if R and not r:return
            for a in (1,2,3):
                if a==x:continue
                b=a^x
                if full([z[2] for z in D]+[a,b]):return D,(a,b),r
            return
        for t in (1,2,3):
            if t==x:continue
            y=t^x
            for n in (1,2,3):
                if (n!=y)!=(i in F):continue
                Q=choose(i+1,n,(*D,(x,y,t,n,int(i in R),int(i in F))),r^(y^n if i in R else 0))
                if Q:return Q
    a=choose()
    assert a
    return a,G

if __name__=='__main__':
    print(json.dumps({i:sample(i) for i in (0,1,3)},separators=(',',':')))
