"""Emit a bounded batch of Haar selected-owner proof sources, not proof verdicts."""
from argparse import ArgumentParser
from pathlib import Path

p = ArgumentParser()
p.add_argument('out',type=Path,help='existing directory')
p.add_argument('--root',type=int,required=True,choices=(0,1,2))
p.add_argument('--depth',type=int,required=True)
p.add_argument('--prefix',type=int,required=True)
p.add_argument('--extra',type=int,choices=(1,2,3),default=1)
a = p.parse_args()
if not 0<=a.depth<=8 or not 0<=a.prefix<2**a.depth or a.depth+a.extra>9:
    p.error('invalid prefix or bounded batch exceeds depth 9')
if a.depth+a.extra!=9:
    p.error('leaves must use the fixed depth-9 roster (4,096 indices each)')
base='namespace Haar319Row\nset_option maxRecDepth 80000\nset_option maxHeartbeats 0\n'
written=[]
def emit(d,ix):
    name=f'SelectedProofR{a.root}D{d:02d}P{ix:03d}'
    bits=', '.join('true' if ix>>i&1 else 'false' for i in reversed(range(d)))
    if d==9:
        imports='import Haar319SelectedJoin\n'
        proof='by unfold SelectedShard; decide +kernel'
    else:
        left=emit(d+1,2*ix)
        right=emit(d+1,2*ix+1)
        imports=f'import {left}\nimport {right}\n'
        proof=f'selectedShard_join _ _ _ {left} {right}'
    src=imports+base+f'''
theorem {name} : SelectedShard {a.root} [{bits}] {21-d} :=
  {proof}
#print axioms {name}
end Haar319Row
'''
    dest=a.out/(name+'.lean')
    if dest.exists() and dest.read_text()!=src:
        raise RuntimeError(f'refusing to replace differing source: {dest}')
    dest.write_text(src)
    written.append(name)
    return name
emit(a.depth,a.prefix)
print('\n'.join(written))
