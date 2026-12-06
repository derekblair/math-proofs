"""Generate small Lean source batches from independently validated catalogue rows."""
from pathlib import Path
from verify import verify
import sys

size=int(sys.argv[1]) if len(sys.argv)>1 else 128
maximum=int(sys.argv[2]) if len(sys.argv)>2 else None
pref=sys.argv[3] if len(sys.argv)>3 else '18'
out=Path(f'lean{pref}')
out.mkdir(exist_ok=True)
def pack(entries,bits):
    return sum(t<<(bits*i) for i,t in enumerate(entries))
with open(f'cubic{pref}.g6') as corpus,open(f'labels{pref}.txt') as cert:
    rows=[(pack((a*32+b for a,b in E),10),pack(L,5)) for n,E,L in verify(corpus,cert)]
if maximum: rows=rows[:maximum]
for i in range(0,len(rows),size):
    batch=rows[i:i+size]
    n=int(pref);m=3*n//2
    name=f'Rows{i//size:04d}'
    data=f'import GracefulCheck\nopen CubicGraceful\nset_option maxHeartbeats 0\n'
    data+=f'\ndef {name} : List (Nat × Nat) := [\n'
    data+=',\n'.join(f'  ({a}, {b})' for a,b in batch)
    data+=f']\n\ntheorem {name}Certified : AllCertified {n} {m} {name} := by decide +kernel\n'
    data+=f'#print axioms {name}Certified\n'
    (out/f'{name}.lean').write_text(data)
print(f'wrote {len(rows)} rows in {(len(rows)+size-1)//size} Lean sources to {out}')
