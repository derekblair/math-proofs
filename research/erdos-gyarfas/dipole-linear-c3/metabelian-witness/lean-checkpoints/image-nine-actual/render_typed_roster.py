from pathlib import Path
import sys

a=Path(sys.argv[1]).resolve()
sys.path.insert(0, str(a))
from render import RAW, params

out=Path(sys.argv[2])
pre=['import AtlasTypedRoster']+[f'import Trace{k:03}' for k in range(len(RAW))]
pre += ['namespace AtlasTypedRoster','open ImageNine NineAdapter NineDag AtlasTraceCheck',
        'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0']
for flavor, ty in [('C9','CycEntry'), ('C3sq','ElmEntry')]:
    pre.append(f'def roster{flavor} : List (Sigma {ty}) := [')
    entries=[]
    for k,key in enumerate(sorted(RAW)):
        f,i,j=key.split('-')
        if f!=flavor:continue
        p=params(f)[int(i)]; m,mi=p[4:6]; x,y=p[-1][int(j)]; n=f'{k:03}'
        if f=='C9':
            code=lambda m:m[0][0]
            point=lambda x:x[0]
        else:
            code=lambda m:27*m[0][0]+9*m[0][1]+3*m[1][0]+m[1][1]
            point=lambda x:3*x[0]+x[1]
        k0=(code(m),point(x),point(y))
        entries.append(f'  ⟨{k0}, ⟨{code(mi)}, data{n}, payload{n}, ok{n}, payloadOK{n}, by decide, inv{n}, traceOK{n}⟩⟩')
    pre.append(',\n'.join(entries))
    pre.append(']')
pre += [
'theorem coversC : (allReps .cyc).all (fun q => (rosterC9.map Sigma.fst).contains q) = true := by decide',
'theorem coversE : (allReps .elm).all (fun q => (rosterC3sq.map Sigma.fst).contains q) = true := by decide',
'theorem cyclicKey (q : Key) (h : q ∈ allReps .cyc) : Nonempty (CycEntry q) := resolve _ _ coversC q h',
'theorem elementaryKey (q : Key) (h : q ∈ allReps .elm) : Nonempty (ElmEntry q) := resolve _ _ coversE q h',
'#print axioms cyclicKey','#print axioms elementaryKey','end AtlasTypedRoster'
]
out.write_text('\n'.join(pre)+'\n')
