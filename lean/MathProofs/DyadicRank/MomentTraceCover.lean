import MathProofs.DyadicRank.MomentTraceCuts

/-! The distinguishing columns of the full matrix work for every
subfamily at once. Different subfamilies need not be disjoint. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset
variable {V : Type} [DecidableEq V] {r v m : ℕ}

def Cover (F : Finset (Finset V)) (m v : ℕ) : Prop :=
  ∃ P : Finset (Finset (Finset V)),
    P.card ≤ m ∧ F ⊆ P.biUnion id ∧ ∀ G ∈ P, VC G v

theorem cover_bound (F : Finset (Finset V)) (U : Finset V) (hu : U.card ≤ r)
    (h : Cover F m v) : (F.image fun z => U ∩ z).card ≤ m * bound r v := by
  obtain ⟨P,hp,hf,hv⟩ := h
  let f (G : Finset (Finset V)) := G.image fun z => U ∩ z
  have hi : f F ⊆ P.biUnion f := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨G,hg,hm⟩ := mem_biUnion.mp (hf hz)
    exact mem_biUnion.mpr ⟨G,hg,mem_image_of_mem _ hm⟩
  calc
    (f F).card ≤ (P.biUnion f).card := card_le_card hi
    _ ≤ ∑ G ∈ P, (f G).card := card_biUnion_le
    _ ≤ ∑ _G ∈ P, bound r v := sum_le_sum fun G hg => image_bound G U hu (hv G hg)
    _ = P.card * bound r v := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hp

variable [Fintype V] {d : ℕ} {N : V → List V} {vs : List V}

theorem count_cover (N : V → List V) (s t : Finset V)
    (hr : (cut (Sparse.host N) s t).rank ≤ r) (hc : Cover (rows N s t) m v) :
    (rows N s t).card ≤ m * bound r v := by
  rw [← restrict_card N s t]
  exact cover_bound _ _ (card_image_le.trans ((MomentTag.width N s t).trans hr)) hc

theorem width_cover (h : bounded (Sparse.host N) r d vs)
    (hc : onCuts N (fun F => Cover F m v) d vs) : Width N (m * bound r v) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := Sparse.split_bounds h
    rw [onCuts] at hc
    obtain ⟨vx,vy,vl,vr⟩ := hc
    rw [Width,onCuts]
    exact ⟨count_cover _ _ _ hx vx,count_cover _ _ _ hy vy,ih hl vl,ih hr vr⟩

end DyadicRank.MomentTrace
