# Emit chord2 search trees as certificates (native, Neon review pending). Node = {"f":[[v,w,cycle8],...], then either
# "deg":v  (deg(v) + #allowed(v) < 4)  or  "br":v, "ch":[[w,child],...]  (children = ALL allowed w of v, in order;
# child i has v-w added and v-w_1..v-w_{i-1} forbidden)}.  Root: cycle 0..L-1 on n vertices.
import sys, json
from chord import c8_through
def build(n,L,dmin=4):
    adj=[set() for _ in range(n)]
    for i in range(L): adj[i].add((i+1)%L); adj[(i+1)%L].add(i)
    forb=set()
    def nc(v): return [w for w in range(n) if w!=v and w not in adj[v] and (min(v,w),max(v,w)) not in forb]
    def rec():
        node={"f":[]}; newf=[]
        for v in range(n):
            for w in range(v+1,n):
                if w not in adj[v] and (v,w) not in forb:
                    adj[v].add(w); adj[w].add(v); c=c8_through(adj,v,w,n); adj[v].discard(w); adj[w].discard(v)
                    if c: forb.add((v,w)); newf.append((v,w)); node["f"].append([v,w,c])
        try:
            for v in range(n):
                if len(adj[v])+len(nc(v))<dmin: node["deg"]=v; return node
            defic=[v for v in range(n) if len(adj[v])<dmin]
            assert defic, 'SURVIVOR'
            v=min(defic,key=lambda v:(len(nc(v))-(dmin-len(adj[v])),v))
            node["br"]=v; node["ch"]=[]; added=[]
            for w in nc(v):
                adj[v].add(w); adj[w].add(v); node["ch"].append([w,rec()]); adj[v].discard(w); adj[w].discard(v)
                e=(min(v,w),max(v,w)); forb.add(e); added.append(e)
            for e in added: forb.discard(e)
            return node
        finally:
            for e in newf: forb.discard(e)
    return rec()
if __name__=='__main__':
    n=int(sys.argv[1]); out={}
    for L in range(9,n+1): out[L]=build(n,L)
    json.dump({"n":n,"trees":out},open(f'cert_chord_{n}.json','w'),separators=(',',':'))
