import MathProofs.PolyspacePoset.Main

/-! A bump is a strict ascent between consecutive tokens. The two endpoint
fields retain core identities. Length distinguishes an empty row from
one whose endpoint is optional. -/

namespace PolyspacePoset

open Finset

variable {α : Type*}

abbrev Key (α : Type*) := Option α × Option α × ℕ

def token [DecidableEq α] (Q : Finset α) (x : Option α) : Option α :=
  x.bind fun a => if a ∈ Q then some a else none

def tokens [DecidableEq α] (Q : Finset α) : Finset (Option α) := insert none (Q.image some)

def keys [DecidableEq α] (Q : Finset α) (m : ℕ) : Finset (Key α) :=
  tokens Q ×ˢ tokens Q ×ˢ range (m+1)

variable [PartialOrder α] [DecidableLT α]

def boundary : Option α → Option α → ℕ
  | some a, some b => if a < b then 1 else 0
  | _, _ => 0

def bumps : List α → ℕ
  | [] => 0
  | x :: w => boundary (some x) w.head? + bumps w

theorem boundary_le (a b : Option α) : boundary a b ≤ 1 := by
  cases a <;> cases b <;> simp [boundary]; split <;> decide

theorem bumps_le (w : List α) : bumps w ≤ w.length - 1 := by
  induction w with
  | nil => simp [bumps]
  | cons a w ih =>
    have := boundary_le (some a) w.head?
    cases w with
    | nil => simp [bumps,boundary]
    | cons b w => rw [bumps]; simp only [List.length_cons] at *; omega

theorem bumps_append (p s : List α) :
    bumps (p ++ s) = bumps p + bumps s + boundary p.getLast? s.head? := by
  induction p with
  | nil => simp [bumps,boundary]
  | cons a p ih =>
    rw [List.cons_append,bumps,ih,bumps]
    cases p <;> simp [boundary,List.getLast?_cons] <;> omega

theorem bumps_dual (w : List α) : bumps (α := αᵒᵈ) w.reverse = bumps w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons]
    have eq := bumps_append (α := αᵒᵈ) w.reverse [a]
    refine eq.trans ?_
    rw [ih,bumps.eq_2 a w]
    have e : boundary (α := αᵒᵈ) w.reverse.getLast? (some a) = boundary (some a) w.head? := by
      rw [List.getLast?_reverse]
      cases w.head? <;> rfl
    exact (congrArg (bumps w + ·) e).trans (Nat.add_comm ..)

def gap (w : List α) (i : ℕ) : ℕ := boundary (w.drop i).head? (w.drop (i+1)).head?

theorem gap_sum (w : List α) (g : ℕ → ℕ) :
    ∑ i ∈ range (w.length-1), g (gap w i) =
      bumps w * g 1 + (w.length-1-bumps w) * g 0 := by
  induction w with
  | nil => simp [bumps]
  | cons a w ih =>
    cases w with
    | nil => simp [bumps,boundary]
    | cons b t =>
      simp only [List.length_cons,Nat.succ_sub_one] at ih ⊢
      rw [sum_range_succ',show (fun i => g (gap (a :: b :: t) (i+1))) =
        (fun i => g (gap (b :: t) i)) from rfl, ih, bumps.eq_2 a (b :: t)]
      have le := bumps_le (b :: t)
      simp only [List.length_cons,Nat.succ_sub_one] at le
      change _ + g (boundary (some a) (some b)) = _
      rw [List.head?_cons]
      have h := boundary_le (some a) (some b)
      rcases (show boundary (some a) (some b) = 0 ∨ boundary (some a) (some b) = 1 by omega) with e|e <;> rw [e]
      · rw [show t.length + 1 - (0 + bumps (b :: t)) = t.length - bumps (b :: t) + 1 by omega]
        ring
      · rw [show t.length + 1 - (1 + bumps (b :: t)) = t.length - bumps (b :: t) by omega]
        ring

theorem bumps_put {w : List α} {x : α} (hf : ∀ y ∈ w, ¬ x < y ∧ ¬ y < x)
    {i : ℕ} (hi : i < w.length-1) :
    bumps (put x w i) + gap w i = bumps w ∧ (put x w i).getLast? = w.getLast? := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    cases w with
    | nil => simp at hi
    | cons b t =>
      cases i with
      | zero =>
        have ha := (hf a (by simp)).2
        have hb := (hf b (by simp)).1
        change bumps (a :: x :: b :: t) + boundary (some a) (some b) = _ ∧ _
        simp [put,bumps,boundary,ha,hb,List.getLast?_cons,Nat.add_comm]
      | succ i =>
        obtain ⟨h,h'⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
          (i := i) (by simp only [List.length_cons] at *; omega)
        change bumps (a :: put x (b :: t) i) + gap (b :: t) i = _ ∧
          (a :: put x (b :: t) i).getLast? = _
        rw [bumps,bumps.eq_2 a (b :: t),Nat.add_assoc,h]
        refine ⟨rfl,?_⟩
        rw [List.getLast?_cons_of_ne_nil (by simp [put]),List.getLast?_cons_cons]
        exact h'

variable [DecidableEq α]

def summary (Q : Finset α) (w : List α) : Key α :=
  (token Q w.head?,token Q w.getLast?,bumps w)

omit [PartialOrder α] [DecidableLT α] in
theorem token_mem (Q : Finset α) (x : Option α) : token Q x ∈ tokens Q := by
  cases x with
  | none => simp [tokens,token]
  | some x => by_cases h : x ∈ Q <;> simp [token,tokens,h]

theorem summary_mem (Q : Finset α) (w : List α) : summary Q w ∈ keys Q w.length := by
  exact mem_product.mpr ⟨token_mem ..,mem_product.mpr
    ⟨token_mem ..,mem_range.mpr (by change bumps w < _; have := bumps_le w; omega)⟩⟩

def afterPut (m : ℕ) (g : Key α → ℕ) (u : Key α) : ℕ :=
  u.2.2 * g (u.1,u.2.1,u.2.2-1) + (m-1-u.2.2) * g u + g (u.1,none,u.2.2)

theorem insert_score {w : List α} {x : α} {R : Finset α} (hne : w ≠ []) (hx : x ∉ R)
    (hf : ∀ y ∈ w, ¬ x < y ∧ ¬ y < x) (g : Key α → ℕ) :
    ∑ i ∈ range w.length, g (summary R (put x w i)) =
      afterPut w.length g (summary R w) := by
  let f := fun e => g (token R w.head?,token R w.getLast?,bumps w - e)
  have le : 0 < w.length := List.length_pos_iff.mpr hne
  have he : ∀ i, (put x w i).head? = w.head? := by
    intro i
    cases w with
    | nil => contradiction
    | cons => rfl
  have h : ∑ i ∈ range (w.length-1), g (summary R (put x w i)) =
      ∑ i ∈ range (w.length-1), f (gap w i) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨a,b⟩ := bumps_put hf (mem_range.mp hi)
    simp only [summary,he,b,f,Nat.eq_sub_of_add_eq a]
  have term : put x w (w.length-1) = w ++ [x] := by
    simp [put,Nat.sub_add_cancel le]
  have no : boundary w.getLast? (some x) = 0 := by
    cases e : w.getLast? with
    | none => rfl
    | some a => simp [boundary,(hf a (List.mem_of_getLast? e)).2]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel le]
  rw [sum_range_succ,h,gap_sum]
  simp only [summary,he]
  simp only [term,bumps_append,List.head?_cons,no]
  simp [afterPut,f,token,hx,bumps,boundary]

end PolyspacePoset
