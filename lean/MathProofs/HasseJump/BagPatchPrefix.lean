import MathProofs.HasseJump.BagPatchCuts
import MathProofs.HasseJump.BagDetourDirectory

/-! # Coverage only along the selected order

Compare a stream of arbitrary cut lists with the wide directory on
the same order. No geometric property of other induced subgraphs is
needed. As in Detour.build, the head is the last vertex inserted.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset

variable {n : ℕ}

abbrev Source (n : ℕ) := Area n → Finset (Area n)

def Along (p : Area n → Prop) : List (Fin n) → Prop
  | [] => p ∅
  | v :: vs => p (insert v vs.toFinset) ∧ Along p vs

def Enough (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n) (U : Area n) :=
  ∀ S, Minimal G U S → S.card ≤ k → S ∈ F U

def extend (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n)
    (U : Area n) (v : Fin n) (old : Finset (Area n)) :=
  (old.image (heir G U v) ∪ (F (insert v U)).image (insert v) ∪
    (F (insert v U)).biUnion (fun s => (F U).image (fun t => s ∪ t))).filter
      (fun B => B.card ≤ k+1)

def rows (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n) :
    List (Fin n) → Finset (Area n)
  | [] => {∅}
  | v :: vs => extend G k F vs.toFinset v (rows G k F vs)

def bank (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n) (vs : List (Fin n)) :=
  insert (∅ : Area n) ((rows G k F vs).biUnion Finset.powerset)

variable {G : Fin n → Fin n → Bool} {k r d q : ℕ} {F : Source n}
  {vs : List (Fin n)} {U B X : Area n}

theorem Along.here {p : Area n → Prop} (h : Along p vs) : p vs.toFinset := by
  cases vs with
  | nil => simpa only [List.toFinset_nil] using (show p ∅ from h)
  | cons v vs => rw [List.toFinset_cons]; exact h.1

theorem Along.imp {p t : Area n → Prop} (h : Along p vs) (step : ∀ U, p U → t U) :
    Along t vs := by
  induction vs with
  | nil => exact step ∅ h
  | cons v vs ih => exact ⟨step _ h.1,ih h.2⟩

theorem includes (sym : ∀ u v, G u v = G v u)
    (ok : Along (Enough G k F) vs) (h : ℕ) :
    build G k h vs ⊆ rows G k F vs := by
  have inc {A} (enough : Enough G k F A) : cuts G A k h ⊆ F A := by
    intro S m
    obtain ⟨p,size⟩ := minimal_of_mem_cuts sym m
    exact enough S p size
  induction vs with
  | nil => exact Subset.rfl
  | cons v vs ih =>
    rw [build,grow,rows,extend]
    intro Y m
    obtain ⟨gen,sz⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨?_,sz⟩
    rcases mem_union.mp gen with prev | two
    · refine mem_union_left _ ?_
      rcases mem_union.mp prev with old | one
      · obtain ⟨R,mr,rfl⟩ := mem_image.mp old
        exact mem_union_left _ (mem_image.mpr ⟨R,ih ok.2 mr,rfl⟩)
      obtain ⟨S,ms,rfl⟩ := mem_image.mp one
      exact mem_union_right _ (mem_image.mpr ⟨S,inc ok.1 ms,rfl⟩)
    obtain ⟨S,ms,hit⟩ := mem_biUnion.mp two
    obtain ⟨T,mt,rfl⟩ := mem_image.mp hit
    exact mem_union_right _ (mem_biUnion.mpr ⟨S,inc ok.1 ms,
      mem_image.mpr ⟨T,inc (Along.here ok.2) mt,rfl⟩⟩)

theorem bank_mem (sym : ∀ u v, G u v = G v u)
    (ok : Along (Enough G k F) vs) (nd : vs.Nodup) (all : vs.toFinset = univ)
    (c : Candidate G univ B) (sz : B.card ≤ k+1) (sub : X ⊆ B) :
    X ∈ bank G k F vs := by
  have m := build_mem sym (h := n+1) (.inr (by omega)) nd (B := B)
    (by rw [all]; exact c) sz
  exact mem_insert_of_mem (mem_biUnion.mpr
    ⟨B,includes sym ok (n+1) m,mem_powerset.mpr sub⟩)

def Packing (G : Fin n → Fin n → Bool) (k r d : ℕ) (U : Area n) :=
  ∀ S, Minimal G U S → S.card ≤ k → Local G U S r d

theorem enough (sym : ∀ u v, G u v = G v u) (ok : Along (Packing G k r d) vs) :
    Along (Enough G k (proposals G k r d)) vs :=
  ok.imp fun _ packed S m sz => proposal_mem sym m.1 sz (packed S m sz)

theorem fallback (G : Fin n → Fin n → Bool) (k d : ℕ) (vs : List (Fin n)) :
    Along (Packing G k n d) vs := by
  have wide (A) : Packing G k n d A := fun _ m _ => local_wide m d
  induction vs with
  | nil => exact wide ∅
  | cons v vs ih => exact ⟨wide _,ih⟩

theorem rows_small (m : B ∈ rows G k F vs) : B.card ≤ k+1 := by
  cases vs with
  | nil =>
    rw [rows,mem_singleton] at m
    simp [m]
  | cons v vs =>
    rw [rows,extend] at m
    exact (mem_filter.mp m).2

theorem rows_card (limit : Along (fun A => (F A).card ≤ q) vs) :
    (rows G k F vs).card ≤ 1 + vs.length * (q + q*q) := by
  induction vs with
  | nil => simp [rows]
  | cons v vs ih =>
    have old := Along.here limit.2
    have step := limit.1
    have bound := ih limit.2
    rw [rows,extend,List.length_cons,Nat.succ_mul]
    refine (card_le_card (filter_subset _ _)).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_image_le.trans step)))
      ((card_biUnion_le_card_mul _ _ q (fun _ _ => card_image_le.trans old)).trans
        (Nat.mul_le_mul_right q step))).trans ?_
    omega

theorem bank_card (limit : Along (fun A => (F A).card ≤ q) vs) :
    (bank G k F vs).card ≤ (1 + vs.length * (q + q*q)) * 2^(k+1) + 1 := by
  unfold bank
  refine (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_biUnion_le_card_mul _ _ (2^(k+1)) ?_).trans
      (Nat.mul_le_mul_right _ (rows_card limit))))
  intro B m
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (rows_small m)

theorem patch_card (G : Fin n → Fin n → Bool) (k r d : ℕ) (vs : List (Fin n)) :
    (bank G k (proposals G k r d) vs).card ≤
      (1 + vs.length * (cap n k r d + cap n k r d * cap n k r d)) * 2^(k+1) + 1 := by
  apply bank_card
  exact (fallback G k d vs).imp (fun A _ => proposals_card G k r d A)

end HasseJump.Frontier.Detour.Patch
