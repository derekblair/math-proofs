import MathProofs.HasseJump.Frontier

/-! # Branching on the interior of one short residual path

At a node X the finder sees only the deletions so far. A failed
lookup can mean either disconnection or exhaustion of the length
allowance. It creates a candidate for a separate connectivity check.
A path with no internal vertex leaves no possible deletion.
-/

namespace HasseJump.Frontier.Detour
open Finset

abbrev Area (n : ℕ) := Finset (Fin n)
abbrev Finder (n : ℕ) := Area n → Option (Area n)

variable {n : ℕ}

/-- Include terminal nodes even at depth zero. Remove previously
deleted vertices from the branch set before making recursive calls. -/
def search (find : Finder n) : ℕ → Area n → Finset (Area n)
  | 0, X =>
    match find X with
    | none => {X}
    | some _ => ∅
  | k+1, X =>
    match find X with
    | none => {X}
    | some P => (P \ X).biUnion fun x => search find k (insert x X)

/-- Count every search node, including repeated subproblems,
dead ends and the final probes at depth zero. -/
def visits (find : Finder n) : ℕ → Area n → ℕ
  | 0, _ => 1
  | k+1, X =>
    match find X with
    | none => 1
    | some P => 1 + ∑ x ∈ (P \ X), visits find k (insert x X)

/-- On every strict subset, the selected path meets a still missing
member of the target. No constraint is placed on unrelated nodes. -/
structure Target (find : Finder n) (S : Area n) : Prop where
  stop : find S = none
  hit : ∀ X, X ⊂ S → ∃ P, find X = some P ∧ ∃ x ∈ (P \ X), x ∈ S

def Bounded (find : Finder n) (L : ℕ) : Prop :=
  ∀ X P, find X = some P → P.card ≤ L

variable {find : Finder n} {S X : Area n} {k L : ℕ}

theorem sound (mem : S ∈ search find k X) :
    X ⊆ S ∧ S.card ≤ X.card + k ∧ find S = none := by
  induction k generalizing X with
  | zero =>
    cases e : find X with
    | none =>
      have eq : S = X := by simpa only [search,e,mem_singleton] using mem
      subst S
      exact ⟨fun _ h => h,le_rfl,e⟩
    | some P => simp [search,e] at mem
  | succ k ih =>
    cases e : find X with
    | none =>
      have eq : S = X := by simpa only [search,e,mem_singleton] using mem
      subst S
      exact ⟨fun _ h => h,Nat.le_add_right _ _,e⟩
    | some P =>
      rw [search,e] at mem
      obtain ⟨x,mx,branch⟩ := mem_biUnion.mp mem
      obtain ⟨sub,sz,done⟩ := ih branch
      rw [card_insert_of_notMem (mem_sdiff.mp mx).2] at sz
      exact ⟨fun _ h => sub (mem_insert_of_mem h),by omega,done⟩

theorem Target.extend (h : Target find S) (sub : X ⊆ S)
    (room : S.card ≤ X.card + k) : S ∈ search find k X := by
  induction k generalizing X with
  | zero =>
    have eq : X = S := eq_of_subset_of_card_le sub (by omega)
    subst X
    simp [search,h.stop]
  | succ k ih =>
    by_cases eq : X = S
    · subst X
      simp [search,h.stop]
    obtain ⟨P,e,x,mx,inS⟩ := h.hit X (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    rw [search,e]
    refine mem_biUnion.mpr ⟨x,mx,ih (insert_subset inS sub) ?_⟩
    rw [card_insert_of_notMem (mem_sdiff.mp mx).2]
    omega

theorem complete (h : Target find S) (size : S.card ≤ k) :
    S ∈ search find k ∅ :=
  h.extend (empty_subset _) (by simpa only [card_empty,zero_add] using size)

private theorem branches (h : Bounded find L) {P : Area n} (e : find X = some P) :
    (P \ X).card ≤ L :=
  (card_le_card (show P \ X ⊆ P from fun _ mv => (mem_sdiff.mp mv).1)).trans (h X P e)

theorem card_search (h : Bounded find L) (pos : 1 ≤ L) (k : ℕ) (X : Area n) :
    (search find k X).card ≤ L^k := by
  induction k generalizing X with
  | zero => cases e : find X <;> simp [search,e]
  | succ k ih =>
    cases e : find X with
    | none =>
      simpa only [search,e,card_singleton] using (Nat.one_le_pow (k+1) L pos :
        1 ≤ L^(k+1))
    | some P =>
      rw [search,e,pow_succ']
      exact (card_biUnion_le_card_mul _ _ (L^k) (fun x _ => ih (insert x X))).trans
        (Nat.mul_le_mul_right _ (branches h e))

theorem visits_le (h : Bounded find L) (pos : 1 ≤ L) (k : ℕ) (X : Area n) :
    visits find k X ≤ (k+1)*L^k := by
  induction k generalizing X with
  | zero => simp [visits]
  | succ k ih =>
    have one : 1 ≤ L^(k+1) := Nat.one_le_pow _ _ pos
    cases e : find X with
    | none =>
      rw [visits,e]
      exact one.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | some P =>
      rw [visits,e]
      calc
        _ ≤ 1 + (P \ X).card * ((k+1)*L^k) := by
          refine Nat.add_le_add_left ?_ _
          exact (sum_le_card_nsmul _ _ _ (fun x _ => ih (insert x X))).trans_eq
            (by rw [smul_eq_mul])
        _ ≤ 1 + L * ((k+1)*L^k) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (branches h e)) _
        _ = 1 + (k+1)*L^(k+1) := by rw [pow_succ]; ring
        _ ≤ (k+1+1)*L^(k+1) := by
          rw [Nat.succ_mul (k+1)]
          omega

end HasseJump.Frontier.Detour
