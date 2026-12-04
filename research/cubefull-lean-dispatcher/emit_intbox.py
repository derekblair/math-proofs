#!/usr/bin/env python3
"""Extract actual rational prunes and emit kernel-decidable integer batches."""
from fractions import Fraction
import argparse
from math import lcm
from pathlib import Path
import sys

def capture(verifier, transcript):
    # Execute only the explicitly provided repository verifier, in read mode.
    source = verifier.read_text()
    needle = '  assert strict>0,(i,strict)\n'
    assert source.count(needle)==1
    source=source.replace(needle, needle+'  capture.append((i, rows, sparse, strict))\n')
    out=[]
    before=sys.argv
    try:
        sys.argv=[str(verifier),'--read',str(transcript)]
        exec(compile(source,str(verifier),'exec'),{'__name__':'__main__','capture':out})
    finally:
        sys.argv=before
    return out

def cleared(rows, sparse, margin):
    data=[]
    for i,v in sparse:
        z=Fraction(v)
        assert z>0
        d=lcm(*(x.denominator for x in rows[i]))
        r=[int(d*x) for x in rows[i]]
        assert all(Fraction(y,d)==x for x,y in zip(rows[i],r))
        data.append((z/d,r))
    D=lcm(*(v.denominator for v,_ in data))
    out=[(int(D*v),r) for v,r in data]
    assert all(v>0 for v,_ in out)
    summed=[sum(v*r[i] for v,r in out) for i in range(7)]
    assert Fraction(sum(min(0,c) for c in summed[:6])+summed[6],D)==margin
    return out

def lean_module(name, entries):
    data=[]
    for i, cert in entries:
        s=', '.join(f'({w}, ⟨'+', '.join(map(str,row))+'⟩)' for w,row in cert)
        data.append(f'  -- zero-based dispatcher call {i}\n  [{s}]')
    return '''import Mathproofs.Cubefull.IntBox

namespace CubefullSearch.IntBox
namespace '''+name+'''

def payload : List (List (ℕ × Row)) := [
'''+',\n'.join(data)+'''
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem validated : payload.all check = true := by decide

theorem batch_sound (cert : List (ℕ × Row)) (h : cert ∈ payload) :
    ¬ ∃ x : Fin 6 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ p ∈ cert, p.2.eval x ≤ 0) :=
  all_sound payload validated cert h

end '''+name+'''
end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.'''+name+'''.batch_sound
'''

def main():
    p=argparse.ArgumentParser()
    p.add_argument('verifier',type=Path)
    p.add_argument('transcript',type=Path)
    p.add_argument('directory',type=Path)
    p.add_argument('--stride',type=int,default=1)
    p.add_argument('--batch',type=int,default=32)
    a=p.parse_args()
    assert a.stride>0 and a.batch>0
    a.directory.mkdir(parents=True,exist_ok=True)
    all_data=capture(a.verifier,a.transcript)
    assert len(all_data)==1650
    packed=[(j,cleared(rows,sparse,margin)) for j,rows,sparse,margin in all_data]
    print('exact clearings',len(packed),'weighted rows',sum(len(x) for _,x in packed))
    selected=packed[::a.stride]
    for lo in range(0,len(selected),a.batch):
        name=f'IntBatch{lo//a.batch:03d}'
        (a.directory/(name+'.lean')).write_text(lean_module(name,selected[lo:lo+a.batch]))
    print('emitted',len(selected),'in',(len(selected)+a.batch-1)//a.batch,'modules')

if __name__=='__main__':
    main()
