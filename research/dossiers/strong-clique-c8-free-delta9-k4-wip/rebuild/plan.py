# clean-rebuild plan: import closure of K4D9F.AxFinal (src modules), stale set = src newer than olean, or a dep's olean newer
# than the module's olean; rebuild set = stale ∪ all transitive importers (within the closure); topological order.
import os, re, json, sys
SRC='/workspace/research/STRC6/k4d9/lean_probe/src'; OD='/workspace/research/STRC6/k4d9_olean'
roots=sys.argv[1:] or ['K4D9F.AxFinal']
imp={}; seen=set(); st=list(roots)
def path(m,base,ext): return os.path.join(base, m.replace('.','/')+ext)
while st:
    m=st.pop()
    if m in seen: continue
    f=path(m,SRC,'.lean')
    if not os.path.exists(f): continue
    seen.add(m)
    ds=re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', open(f).read(), re.M)
    imp[m]=[d for d in ds if os.path.exists(path(d,SRC,'.lean'))]
    st+=imp[m]
mt=lambda p: os.path.getmtime(p) if os.path.exists(p) else None
stale=set(); why={}
for m in imp:
    o=mt(path(m,OD,'.olean')); s=mt(path(m,SRC,'.lean'))
    if o is None: stale.add(m); why[m]='no olean'; continue
    if s>o: stale.add(m); why[m]='src newer'; continue
    for d in imp[m]:
        od=mt(path(d,OD,'.olean'))
        if od and od>o: stale.add(m); why[m]='dep newer: '+d; break
rev={m:[] for m in imp}
for m,ds in imp.items():
    for d in ds: rev[d].append(m)
reb=set(); st=list(stale)
while st:
    m=st.pop()
    if m in reb: continue
    reb.add(m); st+=rev[m]
order=[]; done=set()
def visit(m):
    if m in done: return
    done.add(m)
    for d in imp[m]: visit(d)
    if m in reb: order.append(m)
sys.setrecursionlimit(100000)
for r in roots: visit(r)
print('closure',len(imp),'stale',len(stale),'rebuild',len(order))
from collections import Counter
print(Counter(w.split(':')[0] for w in why.values()))
open('/workspace/research/STRC6/k4d9/rebuild/order.txt','w').write('\n'.join(order)+'\n')
json.dump(why,open('/workspace/research/STRC6/k4d9/rebuild/stale.json','w'),indent=0)
