"""Generate checkable Lean facts from positive-hint RUP, without native evaluators."""
from pathlib import Path
import sys

def parse(stem):
    raw=Path(stem+'.cnf').read_text().splitlines()
    data={i:list(map(int,l.split()[:-1])) for i,l in enumerate(raw[1:],1)}
    actions=[]
    for l in Path(stem+'.lrat').read_text().splitlines():
        t=list(map(int,l.split()));i=t[0];end=t.index(0,1)
        actions.append((i,t[1:end],t[end+1:-1]))
    return data,actions

def b(x):return 'true' if x>0 else 'false'
def c(cl):return ' ∨ '.join([*(f'a {abs(x)} = {b(x)}' for x in cl),'False'])
def select(j,p):return 'Or.inr ('*j+'Or.inl '+p+')'*j
def proof_steps(clauses,cl,ids,indent):
    env={}
    def line(s):return ' '*indent+s
    for j,p in enumerate(cl):
        m=abs(p)
        assert m not in env,(m,cl)
        env[m]=(-p,f'neg{m}')
        yield line(f'have neg{m} : a {m} = {b(-p)} := by')
        yield line(f'  cases he : a {m} with')
        for v in ('false','true'):
            yield line(f'  | {v} => '+('rfl' if v==b(-p) else 'exact False.elim (bad ('+select(j,'he')+'))'))
    for h in ids:
        z=clauses[h]
        assert z and not any(t==env.get(abs(t),(0,''))[0] for t in z)
        unknown=[t for t in z if abs(t) not in env]
        facts=[env[abs(t)][1] for t in z if abs(t) in env]
        bracket='['+', '.join(dict.fromkeys(facts))+']'
        assert len(set(unknown))<=1,(h,unknown)
        if not unknown:
            yield line(f'simpa {bracket} using h{h}')
            return
        p=unknown[0];m=abs(p)
        env[m]=(p,f'val{m}')
        yield line(f'have val{m} : a {m} = {b(p)} := by simpa {bracket} using h{h}')
    raise AssertionError('no conflict')

if __name__=='__main__':
    stem=sys.argv[1];C,A=parse(stem)
    out=['import Std.Sat.CNF.Basic','','set_option maxRecDepth 12000','set_option maxHeartbeats 0','set_option linter.unnecessarySimpa false','namespace '+Path(sys.argv[2]).stem,'',
         'theorem core_unsat (a : Nat → Bool)']
    out += ['  (h'+str(i)+' : '+c(cl)+')' for i,cl in C.items()]
    out += ['  : False := by']
    for i,cl,ids in A:
        if cl:
            out += [f'  have h{i} : {c(cl)} := by',f'    by_cases bad : {c(cl)}','    · exact bad','    · exfalso']
            lines=list(proof_steps(C,cl,ids,6))
            out += lines
        else:out += list(proof_steps(C,cl,ids,2))
        C[i]=cl
    out.extend(['#print axioms core_unsat','end '+Path(sys.argv[2]).stem])
    Path(sys.argv[2]).write_text('\n'.join(out)+'\n')
