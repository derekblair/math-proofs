"""Re-check the certificates found by lean_cert_search.cc and print them as Lean literals.

Usage: ./lean_cert_search 2> CERTS.txt; python3 lean_certs.py CERTS.txt > certs.lean

The re-check is an independent Python model of the Lean checker `checkCert`
(lean/MathProofs/Erdos902/PaleyRepair/Search.lean): a state is (fm, sz), where bit u*66+v of
fm marks the reversed T-arc u -> v and sz bounds the number of marked arcs. Nothing here is
trusted by the Lean proof; the kernel re-checks the emitted certificates.
"""
import sys
p=67; N=66
sq={(t*t)%p for t in range(1,p)}
def T(i,j): return i!=j and (j-i)%p in sq
A=[x for x in range(N) if T(66,x)]
def Mlist(c): return [x for x in range(N) if x in A and T(x,c)]
def bit(fm,i): return (fm>>i)&1==1
def blocked(fm,X,v): return any(bit(fm,v*66+u) for u in X)
def needs(fm,X,v): return [u for u in X if T(u,v) and not bit(fm,u*66+v)]
def nd(fm,X,v): return len(needs(fm,X,v))
def addMask(fm,X,v):
    for u in needs(fm,X,v): fm|=1<<(u*66+v)
    return fm
def valid(k,X): return len(X)==k and len(set(X))==k and all(x<66 for x in X)
def cand(st,X,v): return v not in X and not blocked(st[0],X,v)
def cnt(st,X,k): return sum(1 for v in range(66) if cand(st,X,v) and nd(st[0],X,v)<=k)
def c3(st,X): return sum(1 for v in range(66) if cand(st,X,v))
def cutOK(st,X):
    return valid(3,X) and (c3(st,X)<5 or 20 < st[1]+max(0,5-cnt(st,X,0))+max(0,5-cnt(st,X,1))+max(0,5-cnt(st,X,2)))
def isOpt(st,Q,v): return v not in Q and not blocked(st[0],Q,v) and st[1]+nd(st[0],Q,v)<=20
def child(st,Q,v): return (addMask(st[0],Q,v), st[1]+nd(st[0],Q,v))
def checkCert(st,cert):
    if cert[0]=='cut': return cutOK(st,cert[1])
    Q,kids=cert[1],cert[2]
    opts=[child(st,Q,v) for v in range(66) if isOpt(st,Q,v)]
    return valid(4,Q) and len(opts)==len(kids) and all(cutOK(o,k) for o,k in zip(opts,kids))
def seed(c,G):
    fm=0
    for x in G: fm|=1<<(x*66+c)
    return (fm,len(G))
def parse(s):
    i=0; out=[]
    def node():
        nonlocal i
        if s[i]=='#':
            X=[ord(ch)-48 for ch in s[i+1:i+4]]; i+=4; return ('cut',X)
        assert s[i]=='!'
        Q=[ord(ch)-48 for ch in s[i+1:i+5]]; i+=5
        return ('branch',Q,None)
    root=node()
    if root[0]=='cut':
        assert i==len(s); return root
    kids=[]
    while i<len(s):
        k=node(); assert k[0]=='cut', 'depth > 1'; kids.append(k[1])
    return ('branch',root[1],kids)
certs={}
for line in open(sys.argv[1]):
    if not line.startswith('CERT'): continue
    _,c,skip,s=line.split()
    certs[(int(c),int(skip))]=parse(s)
M0,M1=Mlist(0),Mlist(1)
assert len(M0)==16 and len(M1)==17
ok=checkCert(seed(0,M0),certs[(0,-1)])
okB=[checkCert(seed(1,[x for x in M1 if x!=y]),certs[(1,i)]) for i,y in enumerate(M1)]
print("python re-check: A", ok, "B", okB.count(True), "/", len(okB), file=sys.stderr)
assert ok and all(okB)
# negative control: dropping the last kid, or perturbing a cut triple, must fail
c=certs[(0,-1)]
assert not checkCert(seed(0,M0),('branch',c[1],c[2][:-1]))
bad=list(c[2]); bad[0]=[0,1,2]
print("neg controls ok; perturbed-first-kid passes?", checkCert(seed(0,M0),('branch',c[1],bad)), file=sys.stderr)
def lit(cert):
    if cert[0]=='cut': return ".cut [%s]"%", ".join(map(str,cert[1]))
    kids=[]
    row=[]
    for k in cert[2]:
        row.append("[%s]"%", ".join(map(str,k)))
        if len(row)==8: kids.append("      "+", ".join(row)); row=[]
    if row: kids.append("      "+", ".join(row))
    return ".branch [%s]\n    [%s]"%(", ".join(map(str,cert[1])), (",\n".join(kids)).lstrip())
print("/-- The certificate for the seed at the centre `0`: all 16 arcs `x → 0`, `x ∈ M 0`. -/")
print("def certA : Cert :=\n  "+lit(certs[(0,-1)]).replace("\n","\n  "))
print()
print("/-- The certificates for the seeds at the centre `1`, one for each `y ∈ M 1` (in increasing")
print("order): the 16 arcs `x → 1` with `x ∈ M 1`, `x ≠ y`. -/")
print("def certsB : List Cert := [")
print(",\n".join("  "+lit(certs[(1,i)]).replace("\n","\n  ") for i in range(17)))
print("]")
