from verify import check
from pathlib import Path
from json import dumps
items=sorted(check())
with open('LeafCertificates.lean','w') as out:
 out.write('''import Init.Omega
namespace TiltedGate
def check (n : Nat) (rows : List (List Nat)) (coeffs : List Nat) (d : Nat) : Bool :=
  (d > 0) && (rows.length == coeffs.length) &&
    rows.all (fun row => row.length == n) &&
    (d ≤ coeffs.foldl (· + ·) 0) &&
    (List.range n).all (fun j =>
      ((rows.zip coeffs).foldl (fun s (row, c) => s + c * row[j]!) 0) ≤ d)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
''')
 for i,(rows,coeffs,d) in enumerate(items):
  l=dumps(list(map(list,rows)),separators=(',',', '));c=dumps(coeffs,separators=(',',', '))
  out.write(f'theorem leaf{i} : check {len(rows[0])} {l} {c} {d} = true := by decide +kernel\n')
 out.write('#print axioms leaf0\n#print axioms leaf540\nend TiltedGate\n')
