# chord2 (native, Neon review pending): as chord.py, plus (i) at every node all allowed non-edges whose addition closes
# a C8 are forbidden (each with an explicit witness), optionally (ii) LONG: the fixed cycle 0..L-1 is a longest cycle, so
# an added edge closing a cycle of length > L (explicit witness) is also forbidden; branch on the deficient vertex with the
# fewest spare candidates. Reports nodes, DEG leaves, witnesses.
import sys
from chord import c8_through
def cyc_longer(adj,a,b,n,L):
    seen={b,a}; path=[b]
    def dfs(x):
        if len(path)+1>L and a in adj[x] and len(path)>=2: return True
        for y in adj[x]:
            if y not in seen:
                seen.add(y); path.append(y)
                if dfs(y): return True
                path.pop(); seen.discard(y)
        return False
    return [a]+path if dfs(b) else None
def run(n,L,dmin,long=False,cap=10**8):
    adj=[set() for _ in range(n)]
    for i in range(L): adj[i].add((i+1)%L); adj[(i+1)%L].add(i)
    forb=set(); st={'nodes':0,'leafDEG':0,'wit':0}
    def bad(v,w):
        adj[v].add(w); adj[w].add(v)
        r=c8_through(adj,v,w,n) or (long and cyc_longer(adj,v,w,n,L))
        adj[v].discard(w); adj[w].discard(v)
        return r
    def nc(v): return [w for w in range(n) if w!=v and w not in adj[v] and (min(v,w),max(v,w)) not in forb]
    def rec():
        st['nodes']+=1
        if st['nodes']>cap: raise Exception('cap')
        newf=[]
        for v in range(n):
            for w in range(v+1,n):
                if w not in adj[v] and (v,w) not in forb and bad(v,w):
                    forb.add((v,w)); newf.append((v,w)); st['wit']+=1
        try:
            if any(len(adj[v])+len(nc(v))<dmin for v in range(n)):
                st['leafDEG']+=1; return
            defic=[v for v in range(n) if len(adj[v])<dmin]
            if not defic: raise Exception('SURVIVOR '+str([sorted(a) for a in adj]))
            v=min(defic,key=lambda v:(len(nc(v))-(dmin-len(adj[v])),v))
            added=[]
            for w in nc(v):
                adj[v].add(w); adj[w].add(v); rec(); adj[v].discard(w); adj[w].discard(v)
                e=(min(v,w),max(v,w)); forb.add(e); added.append(e)
            for e in added: forb.discard(e)
        finally:
            for e in newf: forb.discard(e)
    rec(); return st
if __name__=='__main__':
    n=int(sys.argv[1]); d=int(sys.argv[2]); lg=len(sys.argv)>3
    for L in range(n,8,-1):
        print(n,d,L,'long' if lg else '',run(n,L,d,lg),flush=True)
