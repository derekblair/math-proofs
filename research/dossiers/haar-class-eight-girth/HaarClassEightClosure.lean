import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import HaarClassEightWord

/-! Group-theoretic closure of the 68-port certificate. -/
namespace HaarClassEightClosure
open scoped commutatorElement
open HaarClassEightWord
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
variable {G : Type*} [Group G]

abbrev L (G : Type*) [Group G] (i : Nat) :=
  (⊤ : Subgroup G).lowerCentralSeries i

theorem bracket_le (i j : Nat) : ⁅L G i, L G j⁆ ≤ L G (i+j+1) := by
  induction j generalizing G i with
  | zero => exact le_rfl
  | succ j ih =>
    let N := L G (i+j+2)
    let H := G ⧸ N
    let f := QuotientGroup.mk' N
    have hm (k : Nat) : (L G k).map f = L H k := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f
        (QuotientGroup.mk'_surjective N)]
    have hn : L H (i+j+2) = ⊥ := by
      rw [← hm, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have h1 : ⁅⁅(⊤ : Subgroup H), L H i⁆, L H j⁆ = ⊥ := by
      rw [Subgroup.commutator_comm (⊤ : Subgroup H) (L H i)]
      change ⁅L H (i+1), L H j⁆ = ⊥
      apply eq_bot_iff.mpr
      have h := ih (G := H) (i+1)
      rwa [show i+1+j+1 = i+j+2 by omega, hn] at h
    have h2 : ⁅⁅L H i, L H j⁆, (⊤ : Subgroup H)⁆ = ⊥ := by
      apply eq_bot_iff.mpr
      have h := Subgroup.commutator_mono (ih (G := H) i)
        (le_refl (⊤ : Subgroup H))
      have he : ⁅L H (i+j+1), (⊤ : Subgroup H)⁆ = L H (i+j+2) := rfl
      rwa [he, hn] at h
    have h3 : ⁅L H (j+1), L H i⁆ = ⊥ :=
      Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
    have h4 : (⁅L G i, L G (j+1)⁆).map f = ⊥ := by
      rw [Subgroup.map_commutator, hm i, hm (j+1),
        Subgroup.commutator_comm (L H i) (L H (j+1)), h3]
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h4
    change ⁅L G i, L G (j+1)⁆ ≤ N
    exact h4

def port (x y : G) (c : Port) : G :=
  if c = 0 then 1 else if c = 1 then x else y

def eval (x y : G) : Bool → List Port → G
  | _, [] => 1
  | plus, c::cs => (if plus then port x y c else (port x y c)⁻¹) * eval x y (!plus) cs

def cA (x y : G) : G := ⁅x⁻¹,y⁻¹⁆
def pT (x y : G) : G := y*x⁻¹*y⁻¹*x*y⁻¹*x⁻¹*y*x
def qT (x y : G) : G := y*x⁻¹*y⁻¹*x*y⁻¹*x⁻¹

set_option maxHeartbeats 3000000 in
theorem p_id (x y : G) : eval x y true P =
    pT x y * ⁅cA x y,⁅cA x y,y⁆⁆⁻¹ * (pT x y)⁻¹ := by
  norm_num [eval, port, P, cA, pT, commutatorElement_def] <;> group

set_option maxHeartbeats 3000000 in
theorem q_id (x y : G) : eval x y true Q =
    qT x y * ⁅x*x*y⁻¹*x⁻¹,⁅⁅x,y⁆,y⁆⁆⁻¹ * (qT x y)⁻¹ := by
  norm_num [eval, port, Q, qT, commutatorElement_def] <;> group

set_option maxHeartbeats 4000000 in
theorem w_id (x y : G) : eval x y true W =
    (x⁻¹*y*x) * ⁅eval x y true P,eval x y true Q⁆ * (x⁻¹*y*x)⁻¹ := by
  norm_num [eval, port, W, P, Q, commutatorElement_def] <;> group

private theorem inBracket {a b : G} {i j : Nat} (ha : a ∈ L G i) (hb : b ∈ L G j) :
    ⁅a,b⁆ ∈ L G (i+j+1) :=
  bracket_le i j (Subgroup.commutator_mem_commutator ha hb)

private theorem conjugateInv {a : G} {n : Nat} (ha : a ∈ L G n) (t : G) :
    t*a⁻¹*t⁻¹ ∈ L G n :=
  Subgroup.Normal.conj_mem (inferInstance : (L G n).Normal) _ ((L G n).inv_mem ha) _

theorem p_layer (x y : G) : eval x y true P ∈ L G 4 := by
  have hx : x⁻¹ ∈ L G 0 := Subgroup.mem_top _
  have hy : y⁻¹ ∈ L G 0 := Subgroup.mem_top _
  have ha : cA x y ∈ L G 1 := inBracket (i:=0) (j:=0) hx hy
  have hyt : y ∈ L G 0 := Subgroup.mem_top _
  have hb : ⁅cA x y,y⁆ ∈ L G 2 := inBracket (i:=1) (j:=0) ha hyt
  have h : ⁅cA x y,⁅cA x y,y⁆⁆ ∈ L G 4 := inBracket (i:=1) (j:=2) ha hb
  exact Eq.mpr (congrArg (fun z : G => z ∈ L G 4) (p_id x y))
    (conjugateInv (n:=4) h (pT x y))

theorem q_layer (x y : G) : eval x y true Q ∈ L G 3 := by
  have hx : x ∈ L G 0 := Subgroup.mem_top _
  have hy : y ∈ L G 0 := Subgroup.mem_top _
  have ha : ⁅x,y⁆ ∈ L G 1 := inBracket (i:=0) (j:=0) hx hy
  have hb : ⁅⁅x,y⁆,y⁆ ∈ L G 2 := inBracket (i:=1) (j:=0) ha hy
  have ht : x*x*y⁻¹*x⁻¹ ∈ L G 0 := Subgroup.mem_top _
  have h : ⁅x*x*y⁻¹*x⁻¹,⁅⁅x,y⁆,y⁆⁆ ∈ L G 3 := inBracket (i:=0) (j:=2) ht hb
  exact Eq.mpr (congrArg (fun z : G => z ∈ L G 3) (q_id x y))
    (conjugateInv (n:=3) h (qT x y))

theorem closes (nil : L G 8 = ⊥) (x y : G) : eval x y true W = 1 := by
  let m := ⁅eval x y true P,eval x y true Q⁆
  have hc : m ∈ L G 8 := inBracket (i:=4) (j:=3) (p_layer x y) (q_layer x y)
  rw [nil] at hc
  have h : m = 1 := Subgroup.mem_bot.mp hc
  calc
    eval x y true W = (x⁻¹*y*x)*m*(x⁻¹*y*x)⁻¹ := w_id x y
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

end HaarClassEightClosure

#print axioms HaarClassEightClosure.bracket_le
#print axioms HaarClassEightClosure.p_layer
#print axioms HaarClassEightClosure.q_layer
#print axioms HaarClassEightClosure.closes
