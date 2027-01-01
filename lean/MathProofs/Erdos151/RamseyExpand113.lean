import MathProofs.Erdos151.RamseyEnvelope113
import MathProofs.Erdos151.RamseyCritical
import MathProofs.Erdos151.RamseyLayers

/-! Enlarge only the cross edges. Any edge added to reach the high
budget is removable without creating an independent nine. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Envelope113

def Frame (v : P) (N T : Finset P) (rows : P → Finset P) (H : SimpleGraph P) : Prop :=
  TriangleFreeOn H univ ∧ neighborsIn H univ v = N ∧ ∀ x ∈ T, neighborsIn H T x = rows x

def Removable (H : SimpleGraph P) : Prop :=
  ∃ a b, H.Adj a b ∧ ∀ I : Finset P,
    (∀ x ∈ I, ∀ y ∈ I, H.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) → I.card ≤ 8

/-- A test on maximal restorations. Both directions of the edge budget
are in units of ordered incidences. -/
def Expanded : Prop :=
  ∀ (H : SimpleGraph P) (v : P), Thin H univ 8 → (neighborsIn H univ v).card = 8 →
    let T := dual H univ v
    mass H T = 134 ∨ mass H T = 136 →
    Maximal (Frame v (neighborsIn H univ v) T (neighborsIn H T)) H →
    258 ≤ mass H univ → (mass H univ ≤ 262 ∨ Removable H) →
    ∃ p : P ≃ P, ∀ x y, H.Adj (p x) (p y) → joins x y = true

variable {G H : SimpleGraph P}

theorem removable (h : Thin G univ 8) (sub : G ≤ H) (lo : mass G univ ≤ 262)
    (hi : 262 < mass H univ) : Removable H := by
  have extra : ∃ a b, H.Adj a b ∧ ¬ G.Adj a b := by
    by_contra! all
    have eq : G = H := le_antisymm sub (fun {a b} e => all a b e)
    rw [eq] at lo
    omega
  obtain ⟨a,b,e,no⟩ := extra
  refine ⟨a,b,e,fun I small => h.cap I (subset_univ _) ?_⟩
  intro x y i j t
  rcases small x i y j (sub t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no t
  exact no t.symm

theorem extend (test : Expanded) (h : Thin G univ 8) (lo : 258 ≤ mass G univ)
    (hi : mass G univ ≤ 262) {v : P} (d : (neighborsIn G univ v).card = 8)
    (cut : mass G (dual G univ v) = 134 ∨ mass G (dual G univ v) = 136) :
    ∃ p : P ≃ P, ∀ x y, G.Adj (p x) (p y) → joins x y = true := by
  let T := dual G univ v
  let N := neighborsIn G univ v
  obtain ⟨H,sub,mx⟩ := exists_maximal_ge_of_wellFoundedGT
    (Frame v N T (neighborsIn G T)) G ⟨h.tf,rfl,fun _ _ => rfl⟩
  have thin : Thin H univ 8 := ⟨mx.1.1,fun I i e => h.cap I i (e.subgraph sub)⟩
  have same : dual H univ v = T := by rw [dual,mx.1.2.1]; rfl
  have size : mass H T = mass G T :=
    sum_congr rfl fun x i => congrArg card (mx.1.2.2 x i)
  have large : 258 ≤ mass H univ := by
    refine lo.trans (sum_le_sum fun x _ => card_le_card ?_)
    intro y i
    exact mem_neighbors.mpr ⟨mem_univ y,sub (mem_neighbors.mp i).2⟩
  have rate : mass H univ ≤ 262 ∨ Removable H :=
    (le_or_gt _ _).imp_right (removable h sub hi)
  have result := test H v thin (by rw [mx.1.2.1]; exact d)
  dsimp only at result
  rw [same,mx.1.2.1] at result
  have final : Maximal (Frame v N T (neighborsIn H T)) H := by
    refine ⟨⟨thin.tf,mx.1.2.1,fun _ _ => rfl⟩,?_⟩
    intro K frame bigger
    exact mx.2 ⟨frame.1,frame.2.1,fun x i => (frame.2.2 x i).trans (mx.1.2.2 x i)⟩ bigger
  obtain ⟨p,yes⟩ := result (by rw [size]; exact cut) final large rate
  exact ⟨p,fun x y e => yes x y (sub e)⟩

theorem at_cut (test : Expanded) {lo hi : ℕ} {X : P → Finset P} (r : ResidualGraph lo hi X)
    (h : Thin r.graph univ 8) (l : 258 ≤ mass r.graph univ) (u : mass r.graph univ ≤ 262)
    {v : P} (d : (neighborsIn r.graph univ v).card = 8)
    (cut : mass r.graph (dual r.graph univ v) = 134 ∨ mass r.graph (dual r.graph univ v) = 136) :
    Contains34 X :=
  copy r (extend test h l u d cut)

end Erdos151.Envelope113
