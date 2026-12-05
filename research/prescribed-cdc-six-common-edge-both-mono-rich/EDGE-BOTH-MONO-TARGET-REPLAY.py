#!/usr/bin/env python3
"""Independent full masks and paired cost demand replay; no C++ operations."""
import sys
from pathlib import Path
code=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]
code += [[(a,a+1),(a+1,a)] for a in range(4)]
enc={frozenset(x):i for i,x in enumerate(code)}
def reduce(r):
    return frozenset(x for x in r if not any(x!=y and x[0]<=y[0] and x[1]<=y[1] for y in r))
def clear(f,z):
    return not bool(f[z>>6]>>(z&63)&1)
def no_match(e):
    pal=(0,3,1,2)
    def coord(q):
        p,v=q//16,q%16
        return 2+sum(pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1)) for j in range(4))
    M=tuple(q for q in range(256) if clear(e,coord(q)) and clear(e,coord(q^(q//16))))
    x=set(M)
    active=any(all(16*a+b in x for a in range(16)) for b in range(16)) or any(
        all(16*a+b in x for b in range(16)) for a in range(16))
    return tuple(sum(1<<(q-64*k) for q in M if q//64==k) for k in range(4)) if active else None
def target(c):
    out=[]
    for m in range(16):
        keep=[]
        for a,b in [x[0] for x in code[1:14]]:
            yes=True
            for s in (0,1):
                if not m and not s:continue
                x,y=a+s,b+1-s
                a0,b0=min(4,x,y+1),min(4,y,x+1)
                if not any(a0+u>=4 and b0+v>=4 for u,v in code[c[2*m+s-1]]):
                    yes=False;break
            if yes:keep.append((4-a,4-b))
        z=reduce(keep)
        if not z:return None
        out.append(z)
    return out
def main():
    q={}
    n=0
    for row in Path(sys.argv[1]).read_text().splitlines():
        x=list(map(lambda s:int(s,16),row.split()))
        A=no_match(x[:16])
        n+=1
        if A is None:continue
        C=target(x[16:])
        if C is None:continue
        if A not in q:q[A]=C
        else:q[A]=[reduce(a|b) for a,b in zip(q[A],C)]
    assert (n,len(q))==tuple(map(int,sys.argv[2:]))
    for f,c in sorted(q.items()):
        print(*[format(x,'x') for x in (*f,*(enc[t] for t in c))])
    print(n,'literal opponents,',len(q),'exact deduplicated rich mask targets',file=sys.stderr)
if __name__=='__main__':main()
