from profile import C,Q,ignore
from chain import chain_faces,spectra
from certify_figures import ORDER,rename_by_walks,edges
from json import load
from functools import lru_cache
from itertools import product
from collections import defaultdict

@lru_cache(None)
def saturated(i):
    w,c=C[i-1]
    F=chain_faces(w)
    X=FIG[i]
    if i==12:
        iso={u:u for f in F for u in f}
        E=edges(F)
    else:
        iso=rename_by_walks(F,X['chain'])
        E=edges(X['cells'])
    g=defaultdict(set)
    for a,b in E:g[a].add(b);g[b].add(a)
    safe=set(iso.values())
    def sat(x):return len(g[iso[x]])==3 and g[iso[x]]<=safe
    return {j:(int(sat(f[3]))+2*int(sat(f[4]))+4*int(sat(f[2])))
            for j,f in enumerate(F) if w[j]==5}

def profiles(i):
    w,c=C[i-1]
    d=int(36*(Q(17,18)*(len(w)+1)-c))
    if i in ignore:return len(w)+1,d,((0,0),)
    if i in [8,28]:return len(w)+1,d,((0,0),(1,0))
    s=saturated(i)
    def tag(b):
        return sum(1<<(8*j+v) for j,v in s.items() if (b>>j)&1 and v!=7)
    return len(w)+1,d,normalize(tuple((m,tag(b)) for m,b in spectra(w,odd=True,hazards=True)))

def bits(H):
    while H:
        a=(H&-H).bit_length()-1
        H&=H-1
        yield divmod(a,8)

def normalize(O):
    A=set(O)
    return tuple(sorted((m,b) for m,b in A if not any(m==n and e!=b and weaker(b,e) for n,e in A)))

@lru_cache(None)
def weaker(a,b):
    # Every used position in b is also in a and at least as saturated.
    p=dict(bits(a))
    return all(j in p and (p[j]&s)==p[j] for j,s in bits(b))

def mirror(s,O):
    def flip_tag(x):return (x&1)+((x&2)<<1)+((x&4)>>1)
    return normalize(tuple((m,sum(1<<(8*(s-2-j)+flip_tag(v)) for j,v in bits(b))) for m,b in O))

def data():
    T=[(1,22,((0,0),))]+[profiles(i) for i in range(1,37)]
    T={(s,d,min(H,mirror(s,H))) for s,d,H in T}
    def dominates(a,z):
        s,d,H=a
        u,v,B=z
        return s==u and d<=v and any(all(any(m==m0 and weaker(b,b0)
                        for m0,b0 in O) for m,b in H)
                        for O in (B,mirror(s,B)))
    return sorted(a for a in T if not any(b!=a and dominates(b,a) and
                          (not dominates(a,b) or b<a) for b in T))

def forbidden(k,e):
    dist=lambda a,b:min((a-b)%k,(b-a)%k)
    def can(i,j,u,v):
        I=[i,i+1];J=[j,j+1]
        p=min(dist(x,y) for x,y in product(I,J))+4
        for a,b in product(range(2),repeat=2):
            if not(u&(2<<a) or v&(2<<b)) and p>=e and dist(I[a],J[b])+2>=e:
                return True
            if not(u&1 or v&1) and min(dist(I[a],y) for y in J)+3>=e and min(dist(x,J[b]) for x in I)+3>=e:
                return True
        return False
    return [sum(1<<(8*j+v) for j in range(k) if i!=j for v in range(7) if can(i,j,u,v))
             for i in range(k) for u in range(8)]

def safe_caps(T,P):
    caps=[]
    for s,d,H in T:
        ok={m for m,h in H if all(P[8*j+tag]==0 for j,tag in bits(h))}
        assert ok==set(range(max(ok)+1))
        assert ok=={m for m,h in mirror(s,H) if all(P[8*j+tag]==0 for j,tag in bits(h))}
        caps.append((s,d,max(ok)))
    return caps

def unconditional_min(k,e,T):
    C=safe_caps(T,forbidden(k,e))
    bmax=143-2*k
    dp={(0,b):0 for b in range(bmax+1)}
    for n in range(1,k+1):
        for b in range(bmax+1):
            opts=[dp[n-s,b-d]+m for s,d,m in C if (n-s,b-d) in dp]
            if opts:dp[n,b]=min(opts)
    return dp[k,bmax]

def covers_type(a,j,extra):
    s,d,H=a
    t,z,B=profiles(j)
    return s==t and d<=z<=d+extra and any(all(any(m==m0 and weaker(b,b0)
       for m0,b0 in O) for m,b in H) for O in (B,mirror(s,B)))

def main(k,e,T):
    need=64-k
    P=forbidden(k,e)
    assert all(min((i-j)%k,(j-i)%k)>8 for i in range(k)
               for u in range(7) for j,t in bits(P[8*i+u]))
    def words(n,d,A=()):
        if not n:yield A
        for i,(s,z,H) in enumerate(T):
            if n>=s and d>=z:yield from words(n-s,d-z,A+(i,))
    @lru_cache(None)
    def bad(h):
        s=0
        while h:
            a=(h&-h).bit_length()-1;h&=h-1
            s|=P[a]
        return s
    w=orient=z=hard=0
    fallback=[]
    caps=safe_caps(T,P)
    for A in words(k,143-2*k):
        if A>min(A[i:]+A[:i] for i in range(len(A))):continue
        w+=1
        if sum(caps[i][2] for i in A)>=need:
            continue
        hard+=1
        x=0;pos=[]
        for i in A:
            s,d,H=T[i]
            pos.append([tuple((m,b<<(8*x)) for m,b in Z)
                        for Z in sorted({H,mirror(s,H)})])
            x+=s
        for W in product(*pos):
            orient+=1
            Cap=[0]*(len(W)+1);R=[0]*(len(W)+1)
            for i in range(len(W)-1,-1,-1):
                Cap[i]=Cap[i+1]+max(m for m,h in W[i])
                R[i]=R[i+1]
                for _,h in W[i]:R[i]|=h
            @lru_cache(None)
            def check(i,r,ban):
                if not r:return True
                if r>Cap[i]:return False
                for m,h in reversed(W[i]):
                    if m<=r and not h&ban and check(i+1,r-m,(ban|bad(h))&R[i+1]):return True
                return False
            if not check(0,need,0):
                if k==38:
                    assert sorted(A)==[1,12,12,15,15,15,15]
                    extra=143-2*k-sum(T[i][1] for i in A)
                    assert extra==5
                    assert {j for j in range(1,37) if covers_type(T[1],j,extra)}=={1}
                    assert {j for j in range(1,37) if covers_type(T[12],j,extra)}=={30}
                    assert {j for j in range(1,37) if covers_type(T[15],j,extra)}=={14}
                    fallback.append(A)
                else:
                    z+=1
                break
    assert z==0 and len(fallback)==(3 if k==38 else 0)
    print('SATURATION',k,e,w,hard,orient,len(fallback),z,flush=True)
    return w,hard,orient

D=load(open('figure_walks.json'))
FIG=dict(zip(ORDER,D))
def large_no_hazards(T):
    C=[]
    for s,d,H in T:
        I={m for m,b in H if b==0}
        assert I==set(range(max(I)+1))
        C.append((s,d,max(I)))
    D={(0,b):0 for b in range(62)}
    for k in range(1,64):
        for b in range(62):
            vals=[D[k-s,b-d]+m for s,d,m in C if (k-s,b-d) in D]
            if vals:D[k,b]=min(vals)
    P=[D.get((k,143-2*k)) for k in range(41,64)]
    assert P==[26,24,28,31,29,33,36,34,38,41,39,43,46,44,
               48,51,49,53,56,54,None,61,59]
    assert all(p is None or p>=64-k for k,p in enumerate(P,41))
    print('saturation-only radius-free capacities k41–63',P)

if __name__=='__main__':
    e=21;T=data()
    assert [main(k,e,T) for k in [38,39,40]]==[(91618,52548,2019338),
        (72347,10440,759686),(70341,6325,245240)]
    large_no_hazards(T)
