import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import HaarClassElevenWord

/-! Group-theoretic closure of the 78-port certificate. The lower-central bracket lemma is reused from the class-eight dossier. -/
namespace HaarClassElevenClosure
open scoped commutatorElement
open HaarClassElevenWord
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

def h (x y : G) : G := ⁅y,x⁻¹⁆
def qT (x y : G) : G := y*x⁻¹*y⁻¹*x⁻¹*y*x*y⁻¹*x⁻¹
def c (x y : G) : G := ⁅x,y⁆
def r (x y : G) : G := ⁅y,x⁆
def delt (x y : G) : G := ⁅(h x y)⁻¹,(eval x y true Q)⁻¹⁆

theorem q_id (x y : G) : eval x y true Q =
    qT x y * ⁅c x y, ⁅r x y,x⁆⁻¹⁆ * (qT x y)⁻¹ := by
  norm_num [eval, port, Q, qT, c, r, commutatorElement_def] <;> group

theorem p_id (x y : G) : eval x y true P =
    (h x y)⁻¹ * eval x y true Q * h x y := by
  norm_num [eval, port, P, Q, h, commutatorElement_def] <;> group

theorem w_id (x y : G) : eval x y true W =
    (x * eval x y true P) * ⁅eval x y true P,delt x y⁆ * (x * eval x y true P)⁻¹ := by
  norm_num [eval, port, W, P, Q, h, delt, commutatorElement_def] <;> group

private theorem inBracket {a b : G} {i j : Nat} (ha : a ∈ L G i) (hb : b ∈ L G j) :
    ⁅a,b⁆ ∈ L G (i+j+1) :=
  bracket_le i j (Subgroup.commutator_mem_commutator ha hb)

theorem q_layer (x y : G) : eval x y true Q ∈ L G 4 := by
  have hx : x ∈ L G 0 := Subgroup.mem_top _
  have hy : y ∈ L G 0 := Subgroup.mem_top _
  have hc : c x y ∈ L G 1 := inBracket (i:=0) (j:=0) hx hy
  have hr : r x y ∈ L G 1 := inBracket (i:=0) (j:=0) hy hx
  have hm : ⁅r x y,x⁆ ∈ L G 2 := inBracket (i:=1) (j:=0) hr hx
  have hh : ⁅c x y, ⁅r x y,x⁆⁻¹⁆ ∈ L G 4 :=
    inBracket (i:=1) (j:=2) hc ((L G 2).inv_mem hm)
  rw [q_id]
  exact Subgroup.Normal.conj_mem (inferInstance : (L G 4).Normal) _ hh _

theorem p_layer (x y : G) : eval x y true P ∈ L G 4 := by
  rw [p_id]
  simpa only [inv_inv] using
    Subgroup.Normal.conj_mem (inferInstance : (L G 4).Normal)
      _ (q_layer x y) ((h x y)⁻¹)

theorem delt_layer (x y : G) : delt x y ∈ L G 6 := by
  have hx : x⁻¹ ∈ L G 0 := Subgroup.mem_top _
  have hy : y ∈ L G 0 := Subgroup.mem_top _
  have hh : h x y ∈ L G 1 := inBracket (i:=0) (j:=0) hy hx
  exact inBracket (i:=1) (j:=4) ((L G 1).inv_mem hh) ((L G 4).inv_mem (q_layer x y))

theorem closes (nil : L G 11 = ⊥) (x y : G) : eval x y true W = 1 := by
  have hc : ⁅eval x y true P,delt x y⁆ ∈ L G 11 :=
    inBracket (i:=4) (j:=6) (p_layer x y) (delt_layer x y)
  rw [nil] at hc
  rw [w_id, Subgroup.mem_bot.mp hc, mul_one, mul_inv_cancel]

end HaarClassElevenClosure

#print axioms HaarClassElevenClosure.p_layer
#print axioms HaarClassElevenClosure.q_layer
#print axioms HaarClassElevenClosure.delt_layer
#print axioms HaarClassElevenClosure.closes
