"""Generate and dependency-slice one H15 LRAT proof for Lean kernel."""
from pathlib import Path
import subprocess,sys,hashlib,json
assert len(sys.argv)==2, 'pass the CaDiCaL 2.1.2 executable'
assert subprocess.check_output([sys.argv[1],'--version'],text=True).strip()=='2.1.2'
assert not any(Path(f).exists() for f in ('full.cnf','full.lrat','core.cnf','core.lrat','slice.json','H15OriginalVarPilot.lean'))
import verify_projection15
from high19_rootswap_encoder import enc
from check_rup import check
from rup_to_kernel import parse,c,proof_steps
r,s,d=11,0,(0,0,3,7)
F,*_=enc(r,d,15,s)
cnf,z=Path('full.cnf'),Path('full.lrat')
F.save(cnf)
assert hashlib.sha256(cnf.read_bytes()).hexdigest()=='3cb50c4b6bd1bb9dfdb887d7db1b29a2561439afb6f33ac2ec65d344cb90d8ca'
a=subprocess.run([sys.argv[1],'--quiet','--lrat','--no-binary','--plain',str(cnf),str(z)],capture_output=True,text=True)
assert a.returncode==20 and check(cnf,z)==4147
raw=cnf.read_text().splitlines()[1:];m=len(raw)
adds={}
for l in z.read_text().splitlines():
  w=l.split()
  if not w or w[0]=='c' or w[1]=='d':continue
  i=int(w[0]); q=list(map(int,w[1:])); k=q.index(0)
  assert q[-1]==0 and all(t>0 for t in q[k+1:-1])
  adds[i]=(q[:k],q[k+1:-1])
root=next(i for i,(x,h) in adds.items() if not x)
need=set();stack=[root]
while stack:
  i=stack.pop()
  if i in need:continue
  need.add(i)
  if i>m:stack.extend(adds[i][1])
base=sorted(i for i in need if i<=m);trail=sorted(need-set(base))
cmap={i:j for j,i in enumerate(base+trail,1)}
C=[list(map(int,raw[i-1].split()[:-1])) for i in base]
vars=sorted({abs(x) for l in C for x in l}|{abs(x) for i in trail for x in adds[i][0]})
vmap={v:i for i,v in enumerate(vars,1)}
def remap(xs):return [vmap[abs(x)]*(1 if x>0 else -1) for x in xs]
def ln(xs):return ' '.join(map(str,xs))+'\n'
q=Path('core.cnf');p=Path('core.lrat')
q.write_text('p cnf %d %d\n'%(len(vars),len(base))+''.join(ln([*remap(l),0]) for l in C))
p.write_text(''.join(ln([cmap[i],*remap(adds[i][0]),0,*[cmap[h] for h in adds[i][1]],0]) for i in trail))
Path('slice.json').write_text(json.dumps(dict(base=base,variables=vars))+'\n')
assert check(q,p)==len(trail)
print('sliced:',len(base),'clauses',len(vars),'vars',len(trail),'hint lines',flush=True)
C,A=parse('core')
vmap=json.loads(Path('slice.json').read_text())['variables']
def orig(l):return [vmap[abs(x)-1]*(1 if x>0 else -1) for x in l]
C={i:orig(l) for i,l in C.items()};A=[(i,orig(l),hints) for i,l,hints in A]
B=dict(C)
out=['import Std.Sat.CNF.Basic','set_option maxRecDepth 30000',
     'set_option maxHeartbeats 0','set_option linter.unnecessarySimpa false','namespace H15OriginalVarPilot']
for i,L,hints in A:
    assert i not in C
    args=list(dict.fromkeys(hints))
    props=[f'  (h{j} : {c(C[j])})' for j in args]
    out += [f'private theorem step{i} (a : Nat → Bool)',*props,f' : {c(L)} := by']
    if L:
        out += [f'  by_cases bad : {c(L)}','  · exact bad','  · exfalso',*proof_steps(C,L,hints,4)]
    else:
        out += list(proof_steps(C,L,hints,2))
    C[i]=L
out+=['theorem core_unsat (a : Nat → Bool)']
out += [f'  (h{i} : {c(L)})' for i,L in B.items()]
out += [' : False :=']
for i,L,hints in A:
    expr=f'step{i} a '+ ' '.join(f'h{j}' for j in dict.fromkeys(hints))
    if L:
        out += [f'  let h{i} := {expr}']
    else:
        out += [f'  {expr}']
out += ['#print axioms core_unsat','end H15OriginalVarPilot']
Path('H15OriginalVarPilot.lean').write_text('\n'.join(out)+'\n')
