from autocorrelation_gate import H, cut_gate
from pathlib import Path
line, swap, _ = Path('joint-fixture.txt').read_text().splitlines()
a=[0]*128
for token in line.removeprefix('C: ').split(','):
    x,v=map(int,token.split(':')); a[x]=v
s=list(map(abs,a)); b=list(map(abs,H(a)))
_,x,y,*_=swap.split();x,y=int(x),int(y)
b[x],b[y]=b[y],b[x]
assert cut_gate(s,b)=='joint parity'
C=H([v*v for v in b])
eq={}
rhs=[0]
for t in range(1,128):
    S=[x for x in range(128) if s[x] and s[x^t]]
    mask=sum(1<<x for x in S)
    rt=((len(S)-C[t]//128)//4)%2
    rhs.append(rt)
    trace=1<<t
    while mask:
        p=mask.bit_length()
        if p not in eq:
            eq[p]=(mask,rt,trace)
            break
        m,r,q=eq[p]
        mask,rt,trace=mask^m,rt^r,trace^q
    else:
        if rt:
            break
else:
    raise AssertionError('no contradiction')
R=[i for i in range(128) if trace>>i&1]
X=[i for i in range(128) if s[i]]
assert sum(rhs[i] for i in R)%2==1
assert all(sum(s[x^t] for t in R)%2==0 for x in X)
fmt=lambda l:'['+', '.join(map(str,l))+']'
cert=Path('ParityCertificate.lean').read_text()
extra=r'''
namespace WeightedCutFixture
open ParityCertificate
def rows : List Nat := ROWS
def columns : List Nat := COLS
def oddRows : List Nat := ODDROWS
def entry (t x : Nat) : Nat := if columns.contains (t ^^^ x) then 1 else 0
def rhs (t : Nat) : Nat := if oddRows.contains t then 1 else 0
theorem columnsEven : columns.all (fun x => tally rows (fun t => entry t x) % 2 == 0) = true := by decide
theorem rhsOdd : tally rows rhs % 2 = 1 := by decide

theorem tally_mul_right (l : List Nat) (f : Nat → Nat) (c : Nat) :
    tally l (fun t => f t * c) = tally l f * c := by
  induction l with
  | nil => simp [tally]
  | cons a as ih =>
    simp [tally] at ih ⊢
    rw [ih, Nat.add_mul]

theorem rejectsAssignedSigns (sgn : Nat → Nat)
    (h : ∀ t ∈ rows, tally columns (fun x => entry t x * sgn x) % 2 = rhs t % 2) : False := by
  apply ParityCertificate.rejects rows columns (fun t x => entry t x * sgn x) rhs _ rhsOdd h
  intro x hx
  rw [tally_mul_right, Nat.mul_mod]
  have col := List.all_eq_true.mp columnsEven x hx
  have col0 : tally rows (fun t => entry t x) % 2 = 0 := beq_iff_eq.mp col
  simp [col0]

#print axioms rejectsAssignedSigns
end WeightedCutFixture
'''
Path('WeightedCutFixture.lean').write_text(cert+extra.replace('ODDROWS',fmt([t for t in R if rhs[t]])).replace('ROWS',fmt(R)).replace('COLS',fmt(X)))
print('t directions:',R)
print('odd RHS:',[t for t in R if rhs[t]])
