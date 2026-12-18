from collections import deque
from itertools import product
import sys

H=(1,2,3)
B=(0,1)
START=(tuple(int(i==j) for i in H for j in H),(0,1,1,0))
def step(state,marked):
    f,d=state
    out=[]
    for a,b in product(H,repeat=2):
        z=0
        for c in H:
            if c!=b:
                for t in range(4):
                    if f[3*(a-1)+c-1] & 1<<t:
                        z |= 1<<(t^(c^b if marked else 0))
        out.append(z)
    cut=tuple(min(4,min(d[2*a+c]+(c!=marked)+(c!=b) for c in B))
              for a,b in product(B,repeat=2))
    return tuple(out),cut

def closure():
    Q=deque([START]); S={START: ''}
    while Q:
        x=Q.popleft()
        for b in B:
            y=step(x,b)
            if y not in S:
                S[y]=S[x]+str(b);Q.append(y)
    return S

def breadth(state):
    return min(x.bit_count() for x in state[0])

if __name__=='__main__':
    S=closure()
    if '--cert' in sys.argv:
        for (a,d),w in S.items(): print(w or '-',*a,*d)
    else:
        N={x:w for x,w in S.items() if breadth(x)<3}
        assert len(S)==42 and len(N)==14
        assert sorted(N.values(),key=lambda w:(len(w),w))==list(
            ('','0','1','00','01','10','11','001','010','011','100','101','110','0110'))
        assert not any(x!=y and all(not(c&~e) for c,e in zip(y[0],x[0]))
                       and all(a>=b for a,b in zip(y[1],x[1])) for x in N for y in N)
        print('exact 42 joint states, broad 28, narrow 14; max narrow witness word 4; all narrow incomparable')
