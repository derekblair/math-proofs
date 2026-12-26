import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Basic
namespace HubEndpointCheck
def cr (n : ℕ) : ℕ := let k:=n.sqrt; if k*k=n then k else k+1
def beta (p r : ℕ) : ℕ :=
  (((List.range p).map (·+1)).find? fun (b:ℕ) =>
    decide ((0:ℤ)≤(p:ℤ)*(4*(b:ℤ)-r+p-1)+(b:ℤ)*((b:ℤ)-1))).getD (p+1)
def strip (p j : ℕ) : ℕ :=
  if 3≤p ∧ 3*p≤j ∧ j≤4*p-3 then
    let r:=j-2*p
    (List.range p).foldl (fun a k => min a (k+cr (2*p*(r-k))-1-r)) (beta p r)
  else 0
def sFor (d p : ℕ) : ℕ :=
  let j:=d+1-p
  max (cr (2*p*j)) (j+1-j/(2*p)) + strip p j -1
def low (d p : ℕ) : ℕ := (p*(d+1)).sqrt-p+1
def good (d p s r : ℕ) : Bool :=
  let N:=d+p-1
  let D:=max s (p+r-1)
  let T:=N-D
  let X:ℤ:=2*(d:ℤ)-2*s-p+r+4
  decide (4≤T ∧ 8≤D ∧ 4*(N:ℤ)*d < X*((T:ℤ)*D+N))
def pairCheck (d p : ℕ) : Bool :=
  if (d*p)%2 = 1 then true else
    let s:=sFor d p
    let l:=low d p
    let r:=s-1
    let cut:=s+1-p
    let lr:=min r cut
    let hl:=max l (cut+1)
    (if l≤lr then good d p s l else true) &&
    (if hl≤r then good d p s hl && good d p s r else true)
def row (d : ℕ) : Bool := (List.range' 2 (d-1)).all (pairCheck d)
def rows (l h : ℕ) : Bool := (List.range' l (h+1-l)).all row
end HubEndpointCheck
