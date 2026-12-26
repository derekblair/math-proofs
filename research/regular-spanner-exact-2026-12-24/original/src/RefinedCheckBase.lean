import Mathlib.Data.Int.Basic
namespace RefinedCheck
def fnum (D L : ℕ) (A C den : ℤ) (k : ℕ) : ℤ :=
  min (if k≤L then den*k-A else den*k)
      (if 4≤k ∧ k≤D then den*k-C else if 2≤k ∧ k≤min 3 D then 0 else den*k)
def choice (ks : List ℕ) (t : ℕ) : ℕ := ks[t]?.getD 1
def degs (M : ℕ) := List.range' 1 M
def minOK (D L : ℕ) (A C den : ℤ) (ks : List ℕ) : Bool :=
  let M:=max D L
  (degs M).all fun t =>
    let k:=choice ks t
    decide (1≤k ∧ k≤M) &&
    (degs M).all fun e =>
      if t≤e then decide (fnum D L A C den k*e≤fnum D L A C den e*k) else true
def pairOK (D L N : ℕ) (A C den : ℤ) (ks : List ℕ) : Bool :=
  let M:=max D L
  (degs M).all fun a => (degs M).all fun b =>
    let fa:=fnum D L A C den a
    let fb:=fnum D L A C den b
    let t:=max 1 (N-a-b)
    let k:=choice ks t
    (if N≤a+b then decide ((C-2*den)*a*b≤fa*b+fb*a) else true) &&
    (if t≤M then decide ((C-3*den)*a*b*k≤fa*b*k+fb*a*k+fnum D L A C den k*a*b) else true)
def valid (d p m ρ : ℕ) (A C den : ℤ) (ks : List ℕ) : Bool :=
  let D:=m+ρ
  let L:=p+ρ-1
  let N:=d+p-1
  decide (0<den ∧ 0≤A ∧ A≤den ∧ C<4*den ∧
    2*den*d+(2*den-A)*(p+ρ)+2*den*m-4*den<C*d) &&
    minOK D L A C den ks && pairOK D L N A C den ks

structure Witness where
  d : ℕ
  p : ℕ
  m : ℕ
  rho : ℕ
  A : ℤ
  C : ℤ
  den : ℤ
  ks : List ℕ
def checkW (w : Witness) := valid w.d w.p w.m w.rho w.A w.C w.den w.ks
def quad (w : Witness) : ℕ×ℕ×ℕ×ℕ := (w.d,w.p,w.m,w.rho)
end RefinedCheck
