import MathProofs.DyadicRank.StoredBitMixWeights
import Mathlib.Data.ZMod.Basic

/-! A block is a product on the old half, identically zero on the copy.
A vacant row has one constant marker. Block pullbacks use the product
rule even at zero. Their output is a list of additive updates. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit
abbrev Site := ℕ × ℕ
abbrev Weight (q : ℕ) := Site → ZMod q
abbrev Updates (q : ℕ) := List (Site × ZMod q)
variable {q : ℕ}

def members (u : List ℕ) (j : ℕ) :=
  if j < 2 then [j] else
    (((List.range u.length).filter fun i => u[i]? == some (j-2)).map (· + 2))

def factors (n : ℕ) (u : List ℕ) (i : ℕ) : List Site :=
  let x := i % (2*n)
  if x < n then (members u (i / (2*n))).map (fun j => (j,x)) else []

def product (v : Weight q) : List Site → ZMod q
  | [] => 1
  | a :: as => v a * product v as

def changeBy (v d : Weight q) : List Site → ZMod q
  | [] => 0
  | a :: as => d a * product v as + v a * changeBy v d as

def scatter (v : Weight q) : List Site → ZMod q → Updates q
  | [], _ => []
  | a :: as, g => (a, product v as * g) :: scatter v as (v a * g)

def applyTo (d : Weight q) : Updates q → ZMod q
  | [] => 0
  | (a,g) :: us => d a * g + applyTo d us

theorem apply_append (d : Weight q) (us vs : Updates q) :
    applyTo d (us ++ vs) = applyTo d us + applyTo d vs := by
  induction us with
  | nil => simp [applyTo]
  | cons a us ih =>
    rcases a with ⟨i,g⟩
    rw [List.cons_append,applyTo,ih,applyTo,add_assoc]

theorem scatter_spec (v d : Weight q) (as : List Site) (g : ZMod q) :
    applyTo d (scatter v as g) = changeBy v d as * g := by
  induction as generalizing g with
  | nil => simp [scatter,applyTo,changeBy]
  | cons a as ih => rw [scatter,applyTo,ih,changeBy]; ring

theorem scatter_size (v : Weight q) (as : List Site) (g : ZMod q) :
    (scatter v as g).length = as.length := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih => rw [scatter,List.length_cons,ih,List.length_cons]

def assign (n anchor : ℕ) (u : List ℕ) (v : Weight q) (i : ℕ) : ZMod q :=
  if i / (2*n) < opened u + 2 then
    if i % (2*n) < n then product v (factors n u i) else 0
  else if i % (2*n) = n + anchor then 1 else 0

theorem unused {u : List ℕ} {n i : ℕ} (hi : opened u + 2 ≤ i / (2*n)) :
    factors n u i = [] := by
  have he : ((List.range u.length).filter fun j => u[j]? == some (i / (2*n)-2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨_,h⟩ := List.mem_filter.mp hj
    have hm := Mix.below_opened (List.mem_of_getElem? (beq_iff_eq.mp h))
    omega
  have hj : ¬ i / (2*n) < 2 := by omega
  simp [factors,members,hj,he]

theorem member_iff (u : List ℕ) (j k : ℕ) :
    k + 2 ∈ members u (j+2) ↔ u[k]? = some j := by
  simp only [members,show ¬ j+2 < 2 by omega,ite_false,Nat.add_sub_cancel,List.mem_map,
    List.mem_filter,List.mem_range,beq_iff_eq,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i,⟨_,h⟩,rfl⟩
    exact h
  · intro h
    obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨k,⟨hk,h⟩,rfl⟩

end DyadicRank.StoredLift
