from itertools import combinations
from sys import stdin
from domains import D
from odd_deficit import matrices
def same_group(L, A, d, contacts):
    opts=[(a,a+d+w,contacts-2 if w>=2 else 0)
          for w in (1,2,4,8,16,32,64,128) if d+w<=L and not D(d+2*w)
          for a in range(0,L-d-w+1)]
    allowed=[0]*len(opts)
    for i,j in combinations(range(len(opts)),2):
        a,b,_=opts[i];c,f,_=opts[j]
        if b<=c or f<=a:ok=2*d in A
        elif (a<=c and f<=b) or (c<=a and b<=f):ok=False
        else:
            ov=min(b,f)-max(a,c)
            ok=2*(d-ov) in A and not D(2*(max(b,f)-min(a,c)-d))
        if ok:allowed[i]|=1<<j
    best=0
    def search(r, endpoints, private):
        nonlocal best
        best=max(best, endpoints.bit_count()+private)
        while r:
            pick=r&-r;r^=pick
            i=pick.bit_length()-1
            a,b,q=opts[i]
            search(r&allowed[i],endpoints|(1<<a)|(1<<b),private+q)
    search((1<<len(opts))-1,0,0)
    return best

def cap(S,p):
    L=S[-1]; A={L-s for s in S}
    delta=tuple(sorted(A-{0})); quad=matrices(delta)
    E=next(d for d in delta if not d&1)
    total=0
    for d in delta:
        if 2*d not in A:
            contacts=4 if any(d in mat for mat in quad) else 3
            total+=same_group(L,A,d,contacts)
        else:
            C=p*int(d+1<=L and not D(d+2))*(1+int(E//2+1<=min(d,L-d-1) and not D(E+4)))
            k=next((x for x in (2,4,8,16,32,64,128) if x+d<=L and not D(2*x+d)),None)
            if k is None: total+=2*C;continue
            w=d+k
            overlaps=[t for t in (d-E//2,d) if t>=max(1,2*w-L)]
            if len(overlaps)==2 and E==2:overlaps.pop()
            n=min(1+len(overlaps),1+(L-w)//2)
            total+=2*C+4*p*n
    return total
if __name__=='__main__':
    for line in stdin:
        row=list(map(int,line.split()))
        if row[4]<cap(tuple(row[:5]),row[5]):print(line,end='')
