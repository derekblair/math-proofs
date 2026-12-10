# Bitset tameness checker (same definition as tame.py), for large DT graphs.
import sys, re, time
sys.setrecursionlimit(100000)

def spheres(adj, s, n):
    seen=1<<s; fr=1<<s; out=[fr]
    while fr:
        nx_=0; f=fr
        while f:
            b=f&-f; v=b.bit_length()-1; nx_|=adj[v]; f^=b
        nx_&=~seen; seen|=nx_
        if nx_: out.append(nx_)
        fr=nx_
    return out

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m^=b

def sph(S,i): return S[i] if 0<=i<len(S) else 0

def perfect_matching(L, edges):
    """L: list of left vertices; edges[u]: bitmask of right vertices. Return matched count."""
    match={}  # right -> left
    def try_(u, vis):
        avail=edges[u]&~vis[0]
        for v in bits(avail):
            vis[0]|=1<<v
            if v not in match or try_(match[v], vis):
                match[v]=u; return True
        return False
    cnt=0
    # greedy first
    used=0; free=[]
    for u in L:
        a=edges[u]&~used
        if a:
            v=(a&-a).bit_length()-1; match[v]=u; used|=1<<v; cnt+=1
        else: free.append(u)
    for u in free:
        if try_(u,[0]): cnt+=1
    return cnt

def tame_at(adj, n, x, y, cache):
    def S(u):
        if u not in cache: cache[u]=spheres(adj,u,n)
        return cache[u]
    Sx_, Sy_ = S(x), S(y)
    D=next(i for i,m in enumerate(Sx_) if m>>y&1)
    if adj[x].bit_count()!=adj[y].bit_count(): return False,'deg'
    Nx, Ny = adj[x], adj[y]
    Sx=Nx&sph(Sy_,D); Px=Nx&sph(Sy_,D+1)     # Gamma*_y(x), Gamma+_y(x)
    Sy=Ny&sph(Sx_,D); Py=Ny&sph(Sx_,D+1)     # Gamma*_x(y), Gamma+_x(y)
    # need distances between N(x) and N(y): spheres from neighbours of x
    for u in bits(Nx): S(u)
    def layer(Lc, Rc, dd):
        L=[u for u in bits(Lc) if sph(S(u),dd)&Rc]
        Rm=0
        for u in L: Rm|=sph(S(u),dd)&Rc
        return L, Rm
    Lm,Rm=layer(Sx,Sy,D-1)
    L0,R0=layer(Px,Py,D)
    L0m=0
    for u in L0: L0m|=1<<u
    L1,R1=layer(Px&~L0m, Py&~R0, D+1)
    for i,(L,R) in zip((-1,0,1),((Lm,Rm),(L0,R0),(L1,R1))):
        if len(L)!=R.bit_count(): return False, f'size i={i} {len(L)}!={R.bit_count()}'
        if not L: continue
        E={u: sph(S(u),D+i)&R for u in L}
        m=perfect_matching(L,E)
        if m!=len(L): return False, f'no PM i={i} |L|={len(L)} matched={m}'
    return True, ''

def check(adj, n, label, x=0):
    cache={}; Sx=spheres(adj,x,n); ok_all=True
    for D in range(1,len(Sx)):
        y=(Sx[D]&-Sx[D]).bit_length()-1
        t=time.time(); ok,why=tame_at(adj,n,x,y,cache); ok_all&=ok
        print(f'{label} n={n} k={adj[0].bit_count()} d={D}', 'tame' if ok else 'NOT TAME', why, f'{time.time()-t:.1f}s', flush=True)
        if len(cache)>3000: cache.clear()
    return ok_all

def parse_grape(path):
    s=open(path).read()
    s=re.sub(r'#.*','',s); s=re.sub(r'\s+','',s)
    i=s.index('Group('); j=s.index('])',i)
    gens_txt=s[s.index('[',i)+1:j]
    rest=s[j+2:]
    gens=[]
    for g in re.split(r'\)\s*,\s*\(', gens_txt):
        g=g.strip().strip(',').strip()
        if not g.startswith('('): g='('+g
        if not g.endswith(')'): g=g+')'
        perm={}
        for cyc in re.findall(r'\(([^()]*)\)', g):
            pts=[int(t) for t in cyc.replace('\n',' ').split(',') if t.strip()]
            for a,b in zip(pts, pts[1:]+pts[:1]): perm[a]=b
        gens.append(perm)
    reps=[tuple(map(int,e)) for e in re.findall(r'(\d+)\s*,\s*(\d+)', rest[:rest.index(')')])]
    n=max(max(p) for p in gens if p)
    return gens, reps, n

def grape_graph(path):
    gens,reps,n=parse_grape(path)
    adj=[0]*n
    from collections import deque
    seen=set()
    for a,b in reps:
        e=(min(a,b),max(a,b))
        if e in seen: continue
        q=deque([e]); seen.add(e)
        while q:
            a,b=q.popleft(); adj[a-1]|=1<<(b-1); adj[b-1]|=1<<(a-1)
            for g in gens:
                c,d=g.get(a,a),g.get(b,b); f=(min(c,d),max(c,d))
                if f not in seen: seen.add(f); q.append(f)
    return adj,n,len(seen)

if __name__=='__main__':
    for p in sys.argv[1:]:
        t=time.time(); adj,n,m=grape_graph(p)
        degs={a.bit_count() for a in adj}
        print(p.split('/')[-1],'n',n,'edges',m,'degrees',degs,f'{time.time()-t:.1f}s',flush=True)
        if len(degs)!=1 or 0 in degs: print('  irregular/skip'); continue
        check(adj,n,p.split('/')[-1])
