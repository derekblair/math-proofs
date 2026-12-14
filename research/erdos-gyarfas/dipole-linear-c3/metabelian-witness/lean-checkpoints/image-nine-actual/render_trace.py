#!/usr/bin/env python3
"""Generate checked finite trace-model matches for each exact atlas chart."""
from pathlib import Path
import sys
atlas=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(atlas))
from render import RAW, params
out.mkdir(parents=True,exist_ok=True)

def ns(xs):
    return '['+', '.join(map(str,xs))+']'

for n,name in enumerate(sorted(RAW)):
    k,ci,qi=name.split('-')
    p=params(k)[int(ci)]
    f, inv=p[4:6]
    a,b=p[-1][int(qi)]
    typ,fun,encode='Elementary','elementary','encodeE'
    if k=='C9':
        typ,fun,encode='Cyclic','cyclic','encodeC'
        coeff=lambda matrix:str(matrix[0][0])
    else:
        assert k=='C3sq'
        coeff=lambda matrix:'⟨'+', '.join(str(v) for row in matrix for v in row)+'⟩'
    m, mi=map(coeff,(f,inv))
    idx=f'{n:03}'
    s=f'''import AtlasTraceCheck
import Payload{idx}

namespace AtlasTraceCheck
open NineModelParameters NineAdapter NineDag
set_option maxRecDepth 30000
set_option maxHeartbeats 0

-- Raw atlas key: {name}
def params{idx} (s : List Nat) : SlitModelTrace.Parameters {typ} :=
  {fun} {m} {mi} s {ns(a)} {ns(b)}

theorem inv{idx} : ∀ z : {typ}, (params{idx} []).forward ((params{idx} []).backward z) = z :=
  by decide

theorem traceOK{idx} : checkAll params{idx} {encode} data{idx} payload{idx} = true :=
  by decide

#print axioms inv{idx}
#print axioms traceOK{idx}
end AtlasTraceCheck
'''
    (out/f'Trace{idx}.lean').write_text(s)
print(f'Generated {len(RAW)} exact atlas trace bindings')
