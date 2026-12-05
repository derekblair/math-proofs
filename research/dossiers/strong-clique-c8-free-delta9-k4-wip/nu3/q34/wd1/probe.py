import sys, json, os, time
sys.setrecursionlimit(100000)
HERE='/workspace/research/STRC6/k4d9/nu3/q34'; sys.path.insert(0, HERE)
from ctx3 import Ctx, capU, popc, mem, nsub
V=json.load(open(HERE+'/vectors_55.json'))
key=sys.argv[1]; asg=json.loads(sys.argv[2])
v=[x for x in V if x['key']==key][0]
c=Ctx(v['q'],[tuple(e) for e in v['cq']],[tuple(e) for e in v['F']],v['m'])
asg=[tuple(p) for p in asg]
def cntU(asg,u): return sum(1 for a in range(c.q) if mem(c.lookup(asg,a),u))
def covD(B,es,cur):
    if not es: return [cur]
    (a,b)=es[0]; es=es[1:]
    if mem(cur,a) or mem(cur,b): return covD(B,es,cur)
    o=[]
    if not mem(B,a) and c.hamfree(cur|(1<<a)): o+=covD(B,es,cur|(1<<a))
    if not mem(B,b) and c.hamfree(cur|(1<<b)): o+=covD(B,es,cur|(1<<b))
    return o
def DF(u):
    unc=[e for e in c.cq if not mem(c.lookup(asg,e[0]),u) and not mem(c.lookup(asg,e[1]),u)]
    return covD(c.bmask(asg,u),unc,0)
def gate(nu,nv,u,v): return not (v<u or nu==0 or nv==0) and not (u==v and nu<2) and not (u!=v and max(nu,nv)<2)
nW=lambda u: nsub(c.m[u],cntU(asg,u))
free=sum(nsub(nsub(9,popc(c.lookup(asg,b))),c.degQ[b]) for b in range(c.q))
print('q',c.q,'cq',len(c.cq),'m',c.m,'F',v['F'],'free',free,'nW',[nW(u) for u in range(3)])
print('cap',[cntU(asg,u)>capU(c.F,u) for u in range(3)])
D={u:DF(u) for u in range(3)}
print('DF sizes',{u:len(D[u]) for u in D})
for u in range(3):
    print('cl1',u, nW(u)>0 and (not D[u] or all(nW(u)*popc(d,c.q)>free for d in D[u])))
for u in range(3):
    for w in range(3):
        if gate(nW(u),nW(w),u,w):
            print('cl2',u,w, all(not c.compat(u,d,w,e) for d in D[u] for e in D[w]))
