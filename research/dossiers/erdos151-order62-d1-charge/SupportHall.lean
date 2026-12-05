import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

open Finset

namespace ExchangeClauseBridge
variable {V : Type*} [DecidableEq V]

def lone (G : V → V → Prop) (x y : V) : Prop :=
  G x y ∧ ∀ z, ¬ (G x z ∧ G y z)

def clean (G : V → V → Prop) (S : Finset V) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ¬ lone G x y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G x y ∧ G y z ∧ G x z))

theorem shared_owner_no_edge {G : V → V → Prop}
    (sym : ∀ {x y}, G x y → G y x) {x y u : V}
    (hx : lone G x u) (hy : G y u) : ¬ G x y := by
  intro hab
  exact hx.2 y ⟨hab, sym hy⟩

theorem lone_not_triangle {G : V → V → Prop} {x y z : V}
    (hl : lone G x y) (hx : G x z) (hy : G y z) : False :=
  hl.2 z ⟨hx, hy⟩

theorem clean_union {G : V → V → Prop}
    (sym : ∀ {x y}, G x y → G y x)
    {A B : Finset V} (hA : clean G A) (hB : clean G B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G x y) :
    clean G (A ∪ B) := by
  constructor
  · intro x hx y hy h
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hA.1 x hx y hy h
    · exact cross x hx y hy h.1
    · exact cross y hy x hx (sym h.1)
    · exact hB.1 x hx y hy h
  · intro x hx y hy z hz ⟨xy, yz, xz⟩
    rcases mem_union.mp hx with hx | hx <;>
      rcases mem_union.mp hy with hy | hy <;>
      rcases mem_union.mp hz with hz | hz
    · exact hA.2 x hx y hy z hz ⟨xy,yz,xz⟩
    · exact cross x hx z hz xz
    · exact cross x hx y hy xy
    · exact cross x hx y hy xy
    · exact cross y hy x hx (sym xy)
    · exact cross y hy x hx (sym xy)
    · exact cross z hz x hx (sym xz)
    · exact hB.2 x hx y hy z hz ⟨xy,yz,xz⟩

/-- The exact overfull-support clause: if P would replace a smaller set of
owners R, then P contains a globally lone edge or a triangle. -/
theorem crowded_forbidden {G : V → V → Prop}
    (sym : ∀ {x y}, G x y → G y x)
    (S P R : Finset V) (hS : clean G S) (rsub : R ⊆ S)
    (dis : Disjoint S P)
    (cap : ∀ T : Finset V, clean G T → T.card ≤ S.card)
    (owns : ∀ x ∈ P, ∀ y ∈ S, G x y → y ∈ R)
    (larger : R.card < P.card) :
    (∃ x ∈ P, ∃ y ∈ P, lone G x y) ∨
      (∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, G x y ∧ G y z ∧ G x z) := by
  classical
  by_contra n
  have hP : clean G P := by
    constructor
    · intro x hx y hy e
      exact n (Or.inl ⟨x,hx,y,hy,e⟩)
    · intro x hx y hy z hz e
      exact n (Or.inr ⟨x,hx,y,hy,z,hz,e⟩)
  have hA : clean G (S \ R) := by
    constructor
    · intro x hx y hy
      exact hS.1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
    · intro x hx y hy z hz
      exact hS.2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1
  have c : ∀ x ∈ S \ R, ∀ y ∈ P, ¬ G x y := by
    intro x hx y hy e
    exact (mem_sdiff.mp hx).2 (owns y hy x (mem_sdiff.mp hx).1 (sym e))
  have hd : Disjoint (S \ R) P := Disjoint.mono_left sdiff_subset dis
  have b := cap _ (clean_union sym hA hP c)
  rw [card_union_of_disjoint hd, card_sdiff_of_subset rsub] at b
  have rr := card_le_card rsub
  omega

#print axioms shared_owner_no_edge
#print axioms crowded_forbidden
end ExchangeClauseBridge


open Finset
namespace SupportHall
open ExchangeClauseBridge
variable {V : Type*} [DecidableEq V]

/-- Exterior vertices with pairwise and triple-wise common owners form a
clean set in a K4-free graph. They cannot replace fewer owners than vertices. -/
theorem threewise_support_budget (G : V → V → Prop)
    (sym : ∀ {x y}, G x y → G y x)
    (noK4 : ∀ x y z w, G x y → G y z → G x z →
      G x w → G y w → G z w → False)
    (S R P : Finset V) (cleanS : clean G S) (subR : R ⊆ S)
    (external : Disjoint S P)
    (maxS : ∀ T, clean G T → T.card ≤ S.card)
    (owns : ∀ x ∈ P, ∀ y ∈ S, G x y → y ∈ R)
    (pair : ∀ x ∈ P, ∀ y ∈ P, ∃ w, G x w ∧ G y w)
    (triple : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∃ w, G x w ∧ G y w ∧ G z w) :
    P.card ≤ R.card := by
  by_contra h
  rcases crowded_forbidden (fun h => sym h) S P R cleanS subR external maxS owns
      (Nat.lt_of_not_ge h) with hpair | htr
  · obtain ⟨x,hx,y,hy,hl⟩ := hpair
    obtain ⟨w,xw,yw⟩ := pair x hx y hy
    exact hl.2 w ⟨xw,yw⟩
  · obtain ⟨x,hx,y,hy,z,hz,xy,yz,xz⟩ := htr
    obtain ⟨w,xw,yw,zw⟩ := triple x hx y hy z hz
    exact noK4 x y z w xy yz xz xw yw zw

theorem star_support_budget (G : V → V → Prop)
    (sym : ∀ {x y}, G x y → G y x)
    (noK4 : ∀ x y z w, G x y → G y z → G x z →
      G x w → G y w → G z w → False)
    (S R P : Finset V) (cleanS : clean G S) (subR : R ⊆ S)
    (external : Disjoint S P)
    (maxS : ∀ T, clean G T → T.card ≤ S.card)
    (owns : ∀ x ∈ P, ∀ y ∈ S, G x y → y ∈ R)
    (q : V) (common : ∀ x ∈ P, G x q) : P.card ≤ R.card :=
  threewise_support_budget G (fun h => sym h) noK4 S R P cleanS subR external
    maxS owns (fun x hx y hy => ⟨q,common x hx,common y hy⟩)
    (fun x hx y hy z hz => ⟨q,common x hx,common y hy,common z hz⟩)

#print axioms threewise_support_budget
#print axioms star_support_budget
end SupportHall
