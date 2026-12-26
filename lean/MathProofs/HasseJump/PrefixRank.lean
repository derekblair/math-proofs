import MathProofs.HasseJump.Ranking

/-! # Ranking and unranking by queries on partial assignments

The interface receives keys, an evaluator and a count function. The family
occurs in the specification only. Assignments are stored newest first.
-/
namespace HasseJump.PrefixRank
open Finset

variable {A E : Type*}

abbrev Decisions (E : Type*) := List (E × Bool)

def rank (bit : E → A → Bool) (count : Decisions E → ℕ) (x : A) :
    List E → Decisions E → ℕ
  | [], _ => 0
  | e :: es, p =>
    if bit e x = false then rank bit count x es ((e,false)::p)
    else count ((e,false)::p) + rank bit count x es ((e,true)::p)

def unrank (count : Decisions E → ℕ) : List E → Decisions E → ℕ → List Bool
  | [], _, _ => []
  | e :: es, p, i =>
    let z := count ((e,false)::p)
    if i < z then false :: unrank count es ((e,false)::p) i
    else true :: unrank count es ((e,true)::p) (i-z)

theorem unrank_length (count : Decisions E → ℕ) (es : List E) (p : Decisions E) (i : ℕ) :
    (unrank count es p i).length = es.length := by
  induction es generalizing p i with
  | nil => rfl
  | cons e es ih =>
    rw [unrank]
    split <;> rw [List.length_cons,List.length_cons,ih]

def accepts (bit : E → A → Bool) (p : Decisions E) (x : A) : Prop :=
  ∀ q ∈ p, bit q.1 x = q.2

open scoped Classical in
noncomputable def fiber (bit : E → A → Bool) (s : Finset A) (p : Decisions E) :=
  s.filter (accepts bit p)

variable (bit : E → A → Bool) (s : Finset A)

theorem mem_fiber {x : A} {p : Decisions E} :
    x ∈ fiber bit s p ↔ x ∈ s ∧ accepts bit p x := by
  classical
  exact mem_filter

theorem fiber_nil : fiber bit s [] = s := by
  ext x
  simp [mem_fiber,accepts]

theorem fiber_zero (e : E) (p : Decisions E) :
    fiber bit s ((e,false)::p) = zeroPart (bit e) (fiber bit s p) := by
  ext x
  simp only [zeroPart,mem_filter,mem_fiber,accepts,List.forall_mem_cons]
  tauto

theorem fiber_one (e : E) (p : Decisions E) :
    fiber bit s ((e,true)::p) = onePart (bit e) (fiber bit s p) := by
  ext x
  simp only [onePart,mem_filter,mem_fiber,accepts,List.forall_mem_cons]
  have b : (¬ bit e x = false) ↔ bit e x = true := by cases bit e x <;> decide
  rw [b]
  tauto

variable (count : Decisions E → ℕ)
    (correct : ∀ p, count p = (fiber bit s p).card)
include correct

theorem rank_eq (x : A) (es : List E) (p : Decisions E) :
    rank bit count x es p = decisionRank (es.map bit) (fiber bit s p) x := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [rank,List.map_cons,decisionRank,ih,ih,correct,fiber_zero,fiber_one]

/-- Follow the same branch as a distinguished member, at its rank. -/
theorem read_rank (x : A) (es : List E) (p : Decisions E)
    (hx : x ∈ fiber bit s p) (sep : Separates (es.map bit) (fiber bit s p)) :
    unrank count es p (rank bit count x es p) = es.map fun e => bit e x := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons] at sep
    have rest (b : Bool) : Separates (es.map bit) (fiber bit s ((e,b)::p)) := by
      intro y hy z hz agree
      rw [mem_fiber] at hy hz
      simp only [accepts,List.forall_mem_cons] at hy hz
      apply sep y ((mem_fiber bit s).mpr ⟨hy.1,hy.2.2⟩)
        z ((mem_fiber bit s).mpr ⟨hz.1,hz.2.2⟩)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hy.2.1.trans hz.2.1.symm
      · exact agree t h
    have member (b : Bool) (h : bit e x = b) : x ∈ fiber bit s ((e,b)::p) := by
      rw [mem_fiber] at hx ⊢
      exact ⟨hx.1,(List.forall_mem_cons).mpr ⟨h,hx.2⟩⟩
    cases h : bit e x with
    | false =>
      have left := member false h
      have lt : rank bit count x es ((e,false)::p) < count ((e,false)::p) := by
        rw [rank_eq bit s count correct,correct]
        exact ((decision_inverse _ _ (rest false)).1 x left).1
      rw [rank,ite_eq_left h,unrank]
      simp only [List.map_cons,h,ite_eq_left lt,ih _ left (rest false)]
    | true =>
      have right := member true h
      have ge := Nat.le_add_right (count ((e,false)::p)) (rank bit count x es ((e,true)::p))
      have yes : bit e x ≠ false := by simp [h]
      rw [rank,ite_eq_right yes,unrank]
      simp only [List.map_cons,h,ite_eq_right (not_lt.mpr ge),Nat.add_sub_cancel_left,
        ih _ right (rest true)]

/-- Unranking returns the decision vector, including at an empty key list.
No claim is made about an index outside the counting interval. -/
theorem inverse (es : List E) (sep : Separates (es.map bit) s) :
    (∀ x ∈ s, rank bit count x es [] < count [] ∧
      unrank count es [] (rank bit count x es []) = es.map (fun e => bit e x)) ∧
    ∀ i, i < count [] → ∃ x ∈ s, rank bit count x es [] = i ∧
      unrank count es [] i = es.map (fun e => bit e x) := by
  have empty := fiber_nil bit s
  have start : count [] = s.card := by rw [correct,empty]
  have reads (x : A) (hx : x ∈ s) :
      unrank count es [] (rank bit count x es []) = es.map (fun e => bit e x) :=
    read_rank bit s count correct x es [] (by rwa [empty]) (by rwa [empty])
  obtain ⟨lo,onto⟩ := decision_inverse _ _ sep
  constructor
  · intro x hx
    exact ⟨by rw [rank_eq bit s count correct,empty,start]; exact (lo x hx).1,reads x hx⟩
  · intro i hi
    obtain ⟨x,hx,eq⟩ := onto i (by rwa [← start])
    have r : rank bit count x es [] = i := by rw [rank_eq bit s count correct,empty,eq]
    exact ⟨x,hx,r,by rw [← r]; exact reads x hx⟩

end HasseJump.PrefixRank
