import MathProofs.HasseJump.BagPatchDecision

/-! # Certifying completion by counting ordered pairs of full sides

The reference value uses the wide cut family. The faster computation
of that number by a guide table is a separate proof obligation.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset

variable {n : ℕ}

def sides (G : Fin n → Fin n → Bool) (U S : Area n) :=
  ((U \ S).filter fun a => ∀ x ∈ S, linkBit G (U \ S) a x = true).image (sideOf G U S)

def weight (G : Fin n → Fin n → Bool) (U S : Area n) :=
  (sides G U S).card * ((sides G U S).card - 1)

def total (G : Fin n → Fin n → Bool) (U : Area n) (L : Finset (Area n)) :=
  ∑ S ∈ L, weight G U S

def reference (G : Fin n → Fin n → Bool) (k : ℕ) (U : Area n) :=
  total G U (cuts G U k (n+1))

def Certified (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n) (U : Area n) :=
  (∀ S ∈ F U, Minimal G U S ∧ S.card ≤ k) ∧ total G U (F U) = reference G k U

variable {G : Fin n → Fin n → Bool} {U S : Area n} {k : ℕ} {F : Source n}

theorem two_sides (m : Minimal G U S) : 2 ≤ (sides G U S).card := by
  obtain ⟨_,a,ma,b,mb,ne,no,full⟩ := m
  have present (v) (mv : v ∈ U \ S) (sees : ∀ x ∈ S, Link G (U \ S) v x) :
      sideOf G U S v ∈ sides G U S :=
    mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,fun x mx => linkBit_iff.mpr (sees x mx)⟩,rfl⟩
  by_contra! low
  have eq := card_le_one.mp (show (sides G U S).card ≤ 1 by omega)
    _ (present a ma (fun x mx => (full x mx).1))
    _ (present b mb (fun x mx => (full x mx).2))
  have hit : b ∈ sideOf G U S a := by rw [eq]; exact mem_sideOf.mpr ⟨mb,.inl rfl⟩
  exact no ((mem_sideOf.mp hit).2.resolve_left ne.symm)

theorem weight_bounds (m : Minimal G U S) : 2 ≤ weight G U S ∧ weight G U S ≤ n*n := by
  have hi : (sides G U S).card ≤ n := by
    unfold sides
    exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have lo := two_sides m
  have lo' := Nat.mul_le_mul lo (show 1 ≤ (sides G U S).card-1 by omega)
  exact ⟨lo',Nat.mul_le_mul hi ((Nat.sub_le _ _).trans hi)⟩

theorem Certified.enough (cert : Certified G k F U) (sym : ∀ u v, G u v = G v u) :
    Enough G k F U := by
  intro S m sz
  by_contra miss
  have sub : insert S (F U) ⊆ cuts G U k (n+1) := by
    refine insert_subset (mem_cuts_wide sym m sz (by omega)) ?_
    intro T mt
    obtain ⟨minT,small⟩ := cert.1 T mt
    exact mem_cuts_wide sym minT small (by omega)
  have le : total G U (insert S (F U)) ≤ reference G k U :=
    sum_le_sum_of_subset sub
  rw [← cert.2] at le
  unfold total at le
  rw [sum_insert miss] at le
  have pos := (weight_bounds m).1
  omega

theorem certified_iff (sym : ∀ u v, G u v = G v u) :
    Certified G k F U ↔ F U = cuts G U k (n+1) := by
  constructor
  · intro h
    apply Subset.antisymm
    · intro S m
      obtain ⟨p,sz⟩ := h.1 S m
      exact mem_cuts_wide sym p sz (by omega)
    intro S m
    obtain ⟨p,sz⟩ := minimal_of_mem_cuts sym m
    exact h.enough sym S p sz
  intro eq
  refine ⟨?_,congrArg (total G U) eq⟩
  intro S m
  rw [eq] at m
  exact minimal_of_mem_cuts sym m

end HasseJump.Frontier.Detour.Patch

namespace HasseJump.Frontier.Exact.Corridor
open Finset HasseTreedepth Param Detour.Patch

theorem census_joint {P : Poset} {vs : List (Fin P.code.N)} {offer : ℕ → Source P.code.N}
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    (cert : Along (Certified (graph P) (treewidth (HasseAdj P.code.rel))
      (offer (treewidth (HasseAdj P.code.rel)))) vs)
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,recover P vs offer) = ((true,true),true) ∧
      (recover P vs offer).2.2.2.length = 2*P.code.N+1 :=
  recover_checked (offer := offer) nd all (cert.imp fun _ h => h.enough (graph_sym P)) rfl valid

end HasseJump.Frontier.Exact.Corridor
