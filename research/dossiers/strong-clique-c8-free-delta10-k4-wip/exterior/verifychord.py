# Independent replay checker for cert_chord_n.json (native, Neon review pending). Checks, with no search:
#  * each forbidden edge vw has a listed 8-cycle: 8 distinct vertices, consecutive pairs (cyclically) are current edges or vw,
#    and vw itself is one of the 8 cycle pairs;
#  * deg leaf: deg(v) + #{w: w != v, vw not an edge, not forbidden} < 4;
#  * branch: v has deg < 4 and the children list is exactly the allowed w of v, in increasing order.
# Conclusion per (n, L): no C8-free graph on n vertices with min degree >= 4 contains the cycle 0..L-1.
import sys, json
sys.setrecursionlimit(100000)
def check(n,L,root):
    E=set(); 
    for i in range(L): E.add(frozenset((i,(i+1)%L)))
    F=set(); cnt=[0,0]
    def allowed(v): return [w for w in range(n) if w!=v and frozenset((v,w)) not in E and frozenset((v,w)) not in F]
    def go(node):
        cnt[0]+=1; newf=[]
        for v,w,c in node["f"]:
            e=frozenset((v,w)); assert e not in E and e not in F
            assert len(c)==8 and len(set(c))==8 and all(0<=x<n for x in c)
            pairs=[frozenset((c[i],c[(i+1)%8])) for i in range(8)]
            assert e in pairs and all(p in E or p==e for p in pairs)
            F.add(e); newf.append(e); cnt[1]+=1
        if "deg" in node:
            v=node["deg"]; d=sum(1 for w in range(n) if frozenset((v,w)) in E)
            assert d+len(allowed(v))<4
        else:
            v=node["br"]; d=sum(1 for w in range(n) if frozenset((v,w)) in E); assert d<4
            ws=[w for w,_ in node["ch"]]; assert ws==allowed(v), (ws,allowed(v))
            added=[]
            for w,ch in node["ch"]:
                e=frozenset((v,w)); E.add(e); go(ch); E.discard(e); F.add(e); added.append(e)
            for e in added: F.discard(e)
        for e in newf: F.discard(e)
    go(root); return cnt
d=json.load(open(sys.argv[1])); n=d["n"]
for L,t in sorted(d["trees"].items(),key=lambda x:int(x[0])):
    print(n,L,'OK nodes/witnesses',check(n,int(L),t),flush=True)
