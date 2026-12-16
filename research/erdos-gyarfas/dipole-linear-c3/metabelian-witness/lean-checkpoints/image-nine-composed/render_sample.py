#!/usr/bin/env python3
from pathlib import Path
from collections import defaultdict
import json,sys

HERE=Path(__file__).parent
DAG=HERE/'data'
SRC=DAG
sys.path.insert(0,str(DAG))
from render import RAW,params,traces

name='C3sq-0-10'
key=('C3sq',0,10)
raw=RAW[name]
data=params('C3sq')[0];i,j=data[-1][10]
groups=defaultdict(list)
for line in (SRC/'selected-witnesses.jsonl').read_text().splitlines():
    row=json.loads(line)
    if tuple(row[:3])==key:groups[row[3],row[4]].append(row[5:])

basis={}
basis[0]=groups[0,'return'][0][0]
tapes={ix:n for ix,n in enumerate(raw) if n is not None}
trans={}
for p,n in tapes.items():
    H,ret,_,_=groups[p,'return'][0]
    if p in basis:assert basis[p]==H
    basis[p]=H
    origin,start,word,kids=n
    _,keys=traces(data,i,j,origin,start,word)
    bykey=defaultdict(list)
    for ts,r,d,cs in groups[p,'child-basis']:
        assert ts[:-1]==H
        bykey[tuple(ts[-1])].append((ts,r,d,cs))
    assert set(bykey)==set(keys)
    trans[p]=[]
    for k,c in zip(keys,kids,strict=True):
        ws=bykey[k]
        target=[w[1] for w in ws]
        if c in basis:assert basis[c]==target
        basis[c]=target;trans[p].append(ws)
assert len(basis)==len(raw)

def l(v):
    if isinstance(v,(list,tuple)):return '['+', '.join(map(l,v))+']'
    return str(v)

def witness(w):
    ts,r,d,cs=w
    terms='['+', '.join(f'({c}, {l(z)})' for c,z in zip(cs,ts,strict=True))+']'
    return f'⟨{d}, {l(r)}, {terms}⟩'

m,_,_,_,T,_,_=data
out=['''import Compose
import Chart002

namespace NineAdapter
open NineDag IntegerWitnessChecker
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Original atlas raw key C3sq-0-10. -/''',
f'def sampleSpec : ImageSpec := ⟨{m}, {l(T)}, {l(i)}, {l(j)}⟩',
'def sampleData : Payload := #[']
for nd,n in enumerate(raw):
    H=basis[nd]
    if n is None:
        (row,ans),=groups[nd,'terminal-image']
        assert row in H
        out.append(f'  ⟨{l(H)}, none, [], some (.image {l(row)} {l(ans)})⟩,')
    else:
        rt,=groups[nd,'return']
        child='['+',\n    '.join('['+', '.join(map(witness,ws))+']' for ws in trans[nd])+']'
        out.append(f'  ⟨{l(H)}, some {witness(rt)}, {child}, none⟩,')
out += [']', '''theorem sampleChecked : checkPayload sampleSpec data002 sampleData = true :=
  by decide

abbrev node0 : Node := data002[0]'(by decide)
abbrev ev0 : Evidence := sampleData[0]'(by decide)

theorem sampleNode0 : data002[0]? = some node0 := Array.getElem?_eq_getElem (by decide)
theorem sampleEv0 : sampleData[0]? = some ev0 := Array.getElem?_eq_getElem (by decide)

/-- Entire original chart, conditional only on the two input tapes being
realized, the ambient image model, and the standard order-three initial
basis relations. All raw branches and leaves are checked data. -/
theorem sampleChart {G V R : Type} [AddCommGroup G]
    (ev : Eval sampleSpec.dim G) (odd : Nat.card G % 2 = 1)
    (Adj : V → V → Prop) (holds : R → Prop)
    (leafModel : LeafSoundness sampleSpec ev)
    (realize : ∀ (idx : Nat) (n : Node) (e : Evidence) (P : NineDag.Profile) (w : Witness), data002[idx]? = some n → sampleData[idx]? = some e →
      n.profile = some P → e.returnCert = some w →
      Nonempty (Realization ev Adj holds P w))
    (base1 : Ann ev [0,0,3,0]) (base2 : Ann ev [0,0,0,3]) :
    MetabelianTape.ExistsDyadicCycle Adj := by
  apply chartSound ev odd Adj holds ok002 sampleChecked leafModel realize sampleNode0 sampleEv0
  intro r hr
  change r ∈ [[0,0,3,0],[0,0,0,3]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h
  · simpa [h] using base1
  · simpa [h] using base2

#print axioms sampleChecked
#print axioms sampleChart
end NineAdapter''']
Path(sys.argv[1]).write_text('\n'.join(out)+'\n')
print('PASS sample literal binding',name,len(raw),len(tapes),sum(len(xs) for xs in trans.values()),sum(len(ws) for xs in trans.values() for ws in xs))
