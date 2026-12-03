# Bridge B3/B4 generator (native, Neon review pending): per-(F,need) class certificates (classOK), per-Q Lemma QH
# certificates (qhCert: explicit C[Q]-paths), and per-job theorems `job<i> : HypJ G C uu e q cq F need → False`
# (K4D10G/Jobs/*.lean). Python mirrors of the Lean functions are checked against ext43/qfilter43b first.
import json, sys, os, types, itertools, collections
ARGV=list(sys.argv)
for n in ('ortools','ortools.sat','ortools.sat.python','ortools.sat.python.cp_model'): sys.modules[n]=types.ModuleType(n)
sys.modules['ortools.sat.python'].cp_model=sys.modules['ortools.sat.python.cp_model']
here = os.getcwd(); os.chdir('../search'); sys.path.insert(0, '.')
import gen43
src=open('ext43.py').read().split("d=json.load(open('qfilter43b.json'))")[0]
G={}; exec(src, G)
QB=json.load(open('qfilter43b.json')); EXT=json.load(open('ext43.json'))
os.chdir(here)
OUT=os.environ.get('JOUT','../lean/src/K4D10G/Jobs')
D=10
def isF(F,x,y): return any((a==x and b==y) or (a==y and b==x) for a,b in F)
def dF(F,x): return sum(1 for a,b in F if a==x or b==x)
def capU(F,x): return max(0, 10-max(0,3-dF(F,x)))
def cSL(F,m,x,y): return max(0,min(m[x],m[y])-2) if isF(F,x,y) else 0
def rB(F,m,x,y):
    best=cSL(F,m,x,y)
    for v in range(4):
        if v!=x and v!=y and isF(F,x,v) and isF(F,y,v): best=max(best, max(0,cSL(F,m,x,v)+cSL(F,m,y,v)-capU(F,v)))
    return best
ORD=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
def closesU(F,m):
    for o in ORD:
        rs=sorted(rB(F,m,o[i],o[(i+1)%4]) for i in range(4))
        if all(rs[i]>=i+1 for i in range(4)): return True
    return False
def box(c,need):
    out=[]
    for a in range(c[0]+1):
        for b in range(c[1]+1):
            for d in range(c[2]+1):
                if a+b+d<=need and need-(a+b+d)<=c[3]: out.append([a,b,d,need-(a+b+d)])
    return out
QD=gen43.QD
def needof(F,cq): return 7*(D-3)+1-(6-len(F))-len(cq)
# classes
classes={}
def clsid(F,need):
    k=(json.dumps(F),need)
    if k not in classes:
        cap=[capU(F,x) for x in range(4)]
        B=box(cap,need)
        R=[m for m in B if not closesU(F,m)]
        # mirror: closesU == ext43.closes on the whole box
        for m in B:
            assert closesU(F,m) == (G['closes'](F,m,cap) is not None), (F,m)
        classes[k]=(len(classes),F,need,R,len(B))
    return classes[k][0]
# QH certificates
def paths(q,cq,k):
    adj=collections.defaultdict(set)
    for a,b in cq: adj[a].add(b); adj[b].add(a)
    P={}
    def ext(p):
        if len(p)==k:
            P.setdefault((p[0],p[-1]),list(p)); return
        for w in adj[p[-1]]:
            if w not in p: ext(p+[w])
    for a in range(q): ext([a])
    return P
qhs={}
def qhcert(name,A):
    if name in qhs: return qhs[name][0]
    q,cq=QD[name]
    P7=paths(q,cq,7); P6=paths(q,cq,6)
    mem=lambda S,a: (S>>a)&1
    pw=[]; idx={}
    def use(p):
        t=tuple(p)
        if t not in idx: idx[t]=len(pw); pw.append(p)
    Lf=[]
    for S in range(2**q):
        wit=[p for (a,b),p in P7.items() if a!=b and mem(S,a) and mem(S,b)]
        if wit: use(wit[0])
        else: Lf.append(S)
    for S in Lf:
        for T in Lf:
            cov=all(mem(S,a) or mem(S,b) or mem(T,a) or mem(T,b) for a,b in cq)
            if not cov: continue
            wit=[p for (a,b),p in P6.items() if a!=b and mem(S,a) and mem(T,b)]
            assert wit, ('pairOK true', name)
            use(wit[0])
    assert max(bin(S).count('1') for S in Lf)<=A
    qhs[name]=(len(qhs),name,q,cq,pw,Lf,A)
    return qhs[name][0]
# vector index for check43-closed vectors
VL={}
for line in open('V_LIST.txt'):
    i,name,F,m=line.split(); VL[(name,json.dumps(json.loads(F)),json.dumps(json.loads(m)))]=int(i)
EXTD={(n,json.dumps(F)):b for n,F,_,b in EXT}
jobs=[]
for name,F,A in QB['closed']:
    q,cq=QD[name]; need=needof(F,cq); c=clsid(F,need); R=classes[(json.dumps(F),need)][3]
    assert all(max(m)>A for m in R)
    jobs.append(('qh',name,F,need,c,qhcert(name,A),A))
for name,F in QB['open']:
    q,cq=QD[name]; need=needof(F,cq); c=clsid(F,need); R=classes[(json.dumps(F),need)][3]
    bad=EXTD[(name,json.dumps(F))]
    assert sorted(map(tuple,R))==sorted(map(tuple,bad)), (name,F)
    vids=[VL[(name,json.dumps(F),json.dumps(m))] for m in bad]
    jobs.append(('bad',name,F,need,c,vids,None))
print('jobs',len(jobs),collections.Counter(j[0] for j in jobs),'classes',len(classes),'qh certs',len(qhs),
      'max box',max(v[4] for v in classes.values()),'sum R',sum(len(v[3]) for v in classes.values()),
      'max pw',max(len(v[4]) for v in qhs.values()),'max Lf',max(len(v[5]) for v in qhs.values()))
if '--emit' not in ARGV: sys.exit()
os.makedirs(OUT,exist_ok=True)
def lp(ps): return '[' + ', '.join('(%d, %d)' % tuple(p) for p in ps) + ']'
def ln(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def lln(xss): return '[' + ', '.join(ln(x) for x in xss) + ']'
HDR='\n@[expose] public section\nnamespace K4D10G.Jobs\nopen K4D10C K4D10G\n\n'
mods=[]
CL=sorted(classes.values()); B=6
for k in range(0,len(CL),B):
    s='module\n\npublic import K4D10G.Box\n\n/-! (4,3) class certificates %d (generated by gen43cert/gen_jobs.py; native, Neon review pending): every box\nvector of (F, need) is closesU or in the residual R. -/\n'%(k//B)+HDR
    for cid,F,need,R,nb in CL[k:k+B]:
        s+='/-- F = %s, need = %d, box %d, residual %d -/\ndef R%d : List (List Nat) := %s\n\ntheorem cls%d : classOK %s %d R%d = true := by decide +kernel\n\n'%(json.dumps(F).replace(' ',''),need,nb,len(R),cid,lln(R),cid,lp(F),need,cid)
    s+='end K4D10G.Jobs\nend\n'
    open(os.path.join(OUT,'Cls%d.lean'%(k//B)),'w').write(s); mods.append('K4D10G.Jobs.Cls%d'%(k//B))
clsmod={c[0]:'K4D10G.Jobs.Cls%d'%(i//B) for i,c in enumerate(CL)}
QL=sorted(qhs.values()); BQ=4
for k in range(0,len(QL),BQ):
    s='module\n\npublic import K4D10G.QH\n\n/-! Lemma QH certificates %d (generated by gen43cert/gen_jobs.py; native, Neon review pending). -/\n'%(k//BQ)+HDR
    for qid,name,q,cq,pw,Lf,A in QL[k:k+BQ]:
        s+='/-- %s: A = %d, %d Ham-free masks, %d paths -/\ntheorem qh%d : qhCert %d %s %s %s %d = true := by decide +kernel\n\n'%(name,A,len(Lf),len(pw),qid,q,lp(cq),lln(pw),ln(Lf),A)
    s+='end K4D10G.Jobs\nend\n'
    open(os.path.join(OUT,'QH%d.lean'%(k//BQ)),'w').write(s); mods.append('K4D10G.Jobs.QH%d'%(k//BQ))
qhmod={v[0]:'K4D10G.Jobs.QH%d'%(i//BQ) for i,v in enumerate(QL)}
BJ=40; jmods=[]
for k in range(0,len(jobs),BJ):
    chunk=jobs[k:k+BJ]; imps=set()
    for j in chunk:
        imps.add(clsmod[j[4]])
        if j[0]=='qh': imps.add(qhmod[j[5]])
        else: imps.update('K4D10G.V.V%d.Main'%v for v in j[5])
    s='module\n\npublic import K4D10G.Box\n'+''.join('public import %s\n'%x for x in sorted(imps))
    s+='\n/-! (4,3) jobs %d..%d (generated by gen43cert/gen_jobs.py; native, Neon review pending): no configuration satisfies\n`HypJ` for these (Q, F, need). -/\n'%(k,k+len(chunk)-1)+HDR
    s+='variable {X : Type*} [Fintype X] [DecidableEq X] {G C : SimpleGraph X} [DecidableRel G.Adj] [DecidableRel C.Adj]\n  {uu e : Nat → X}\n\n'
    for i,j in enumerate(chunk, start=k):
        kind,name,F,need,c,x,A=j; q,cq=QD[name]
        st='theorem job%d (H : HypJ G C uu e %d %s %s %d) (v0 : X) : False :=\n'%(i,q,lp(cq),lp(F),need)
        if kind=='qh':
            body='  job_qh H v0 cls%d qh%d (by decide +kernel)\n'%(c,x)
        else:
            hb='fun _ h => absurd h List.not_mem_nil'
            for v in reversed(x): hb='List.forall_mem_cons.2 ⟨K4D10G.V.V%d.closed, %s⟩'%(v,hb)
            body='  job_bad (bad := %s) H v0 cls%d (by decide +kernel)\n    (%s)\n'%(lln([json.loads(open('V_LIST.txt').read().splitlines()[v].split()[3]) for v in x]),c,hb)
        s+='/-- %s, F = %s (%s) -/\n'%(name,json.dumps(F).replace(' ',''),kind)+st+body+'\n'
    s+='end K4D10G.Jobs\nend\n'
    open(os.path.join(OUT,'J%d.lean'%(k//BJ)),'w').write(s); jmods.append('K4D10G.Jobs.J%d'%(k//BJ))
os.makedirs('jobs', exist_ok=True)  # jobs/ is not shipped in the PR (Neon review #269 MAJOR-2)
json.dump([[j[0],j[1],j[2],j[3],j[4],j[5],j[6]] for j in jobs],open('jobs/JOBS.json','w'))
open('jobs/MODULES.txt','w').write('\n'.join(mods+jmods)+'\n')
print('modules',len(mods),'job modules',len(jmods))
