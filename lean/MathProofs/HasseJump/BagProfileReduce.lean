import MathProofs.HasseJump.BagProfileBounds
import MathProofs.HasseJump.BagProfileSums

/-! # Computing short representatives for joins

Scan pairs of positions in order. An adjacent duplicate loses its
second copy. A longer bracket loses just its interior. There is no
assumption of uniqueness of the final reduced word.
-/

namespace HasseJump.Frontier.Profile

def bracket (w : List ℕ) (i j : ℕ) : Prop :=
  i < j ∧ j < w.length ∧ (i+1 < j ∨ w.getD i 0 = w.getD j 0) ∧
  ∀ t ∈ List.range w.length, i ≤ t → t ≤ j →
    (w.getD i 0 ≤ w.getD t 0 ∧ w.getD t 0 ≤ w.getD j 0) ∨
    (w.getD j 0 ≤ w.getD t 0 ∧ w.getD t 0 ≤ w.getD i 0)

instance (w : List ℕ) (i j : ℕ) : Decidable (bracket w i j) := by
  unfold bracket
  infer_instance

def choices (w : List ℕ) :=
  ((List.range w.length).flatMap fun i => (List.range w.length).map fun j => (i,j)).filter
    fun p => decide (bracket w p.1 p.2)

def shorten (w : List ℕ) (i j : ℕ) :=
  w.take i ++ (if i+1 < j then [w.getD i 0,w.getD j 0] else [w.getD i 0]) ++
    w.drop (j+1)

def reduceAux : ℕ → List ℕ → List ℕ
  | 0, w => w
  | f+1, w =>
    match choices w with
    | [] => w
    | (i,j) :: _ => reduceAux f (shorten w i j)

def reduce (w : List ℕ) := reduceAux w.length w

variable {w : List ℕ} {i j : ℕ}

theorem choice_iff : (i,j) ∈ choices w ↔ bracket w i j := by
  rw [choices,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (h.1.trans h.2.1),
    List.mem_map.mpr ⟨j,List.mem_range.mpr h.2.1,rfl⟩⟩

theorem typical_of_empty (none : choices w = []) : Typical w := by
  have bad (i j) (h : bracket w i j) : False := by
    have p := choice_iff.mpr h
    rw [none] at p
    exact List.not_mem_nil p
  constructor
  · intro i hi equal
    refine bad i (i+1) ⟨by omega,hi,Or.inr equal,?_⟩
    intro t _ lo up
    change w.getD i 0 = w.getD (i+1) 0 at equal
    left
    rcases (show t = i ∨ t = i+1 by omega) with rfl | rfl <;> omega
  intro i j far hi hit
  exact bad i j ⟨by omega,hi,Or.inl far,fun t _ => hit t⟩

private theorem split_word (a : i < j) (b : j < w.length) :
    w = w.take i ++ (w.getD i 0 ::
      (((w.drop (i+1)).take (j-(i+1))) ++ [w.getD j 0])) ++ w.drop (j+1) := by
  have mid := List.take_append_drop (j-(i+1)) (w.drop (i+1))
  rw [List.drop_drop,show i+1+(j-(i+1)) = j by omega,List.drop_eq_getElem_cons b] at mid
  have hi := a.trans b
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ b,
    List.append_assoc,List.cons_append,List.append_assoc,List.singleton_append,mid,
    ← List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem shorten_spec (h : bracket w i j) :
    Same w (shorten w i j) ∧ (shorten w i j).length < w.length := by
  obtain ⟨a,b,c,d⟩ := h
  let m := (w.drop (i+1)).take (j-(i+1))
  have inside (z) (hz : z ∈ m) : (w.getD i 0 ≤ z ∧ z ≤ w.getD j 0) ∨
      (w.getD j 0 ≤ z ∧ z ≤ w.getD i 0) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hz
    dsimp only [m] at ht ⊢
    rw [List.length_take,List.length_drop] at ht
    have pos : i+1+t < w.length := by omega
    have hit := d (i+1+t) (List.mem_range.mpr pos) (by omega) (by omega)
    rw [List.getD_eq_getElem _ _ pos] at hit
    rw [List.getElem_take,List.getElem_drop]
    exact hit
  constructor
  · have eq := split_word a b
    change w = w.take i ++ (w.getD i 0 :: (m ++ [w.getD j 0])) ++ w.drop (j+1) at eq
    unfold shorten
    by_cases far : i+1 < j
    · have step := Same.shortcut (w.getD i 0) (w.getD j 0) m (by
        rcases le_total (w.getD i 0) (w.getD j 0) with le | ge
        · left
          intro z hz
          have e := inside z hz
          omega
        right
        intro z hz
        have e := inside z hz
        omega)
      rw [if_pos far]
      have lifted := step.context (w.take i) (w.drop (j+1))
      rwa [← eq] at lifted
    have empty : m = [] := by simp [m,Nat.sub_eq_zero_of_le (by omega : j ≤ i+1)]
    have same := c.resolve_left far
    rw [empty,List.nil_append,← same] at eq
    rw [if_neg far]
    have lifted := (Same.repeat_two (w.getD i 0)).context (w.take i) (w.drop (j+1))
    rwa [← eq] at lifted
  unfold shorten
  split <;> simp only [List.length_append,List.length_take,List.length_drop,
    List.length_cons,List.length_nil] <;> omega

theorem reduceAux_spec {f : ℕ} (fuel : w.length ≤ f) :
    Same w (reduceAux f w) ∧ Typical (reduceAux f w) := by
  induction f generalizing w with
  | zero =>
    have eq : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨⟨.nil,.nil⟩,typical_of_empty (w := []) rfl⟩
  | succ f ih =>
    rw [reduceAux]
    cases e : choices w with
    | nil => exact ⟨⟨.refl _,.refl _⟩,typical_of_empty e⟩
    | cons p ps =>
      obtain ⟨i,j⟩ := p
      have mem : (i,j) ∈ choices w := by rw [e]; exact List.mem_cons_self
      obtain ⟨same,short⟩ := shorten_spec (choice_iff.mp mem)
      obtain ⟨rest,ok⟩ := ih (w := shorten w i j) (by omega)
      exact ⟨same.trans rest,ok⟩

theorem reduce_spec (w : List ℕ) : Same w (reduce w) ∧ Typical (reduce w) :=
  reduceAux_spec le_rfl

theorem reduce_length {K : ℕ} (h : ∀ x ∈ w, x ≤ K) : (reduce w).length ≤ 2*K+1 :=
  (reduce_spec w).2.length_le ((reduce_spec w).1.2.cap h)

theorem reduce_join (k : ℕ) (a b : List ℕ) :
    (sums k a b).isEmpty = false ↔ (sums k (reduce a) (reduce b)).isEmpty = false :=
  sums_iff (reduce_spec a).1 (reduce_spec b).1

end HasseJump.Frontier.Profile
