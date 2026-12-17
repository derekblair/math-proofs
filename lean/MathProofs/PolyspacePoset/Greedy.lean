import MathProofs.PolyspacePoset.Chosen

/-! First-hit matching. One forward search returns the partner and
the residual list, without a second equality search. Each probe has
its own cost. Retain all record space during the entire construction. -/
namespace PolyspacePoset.Volume
open Machine

variable {α : Type} {k d w n : ℕ}

def seek (w : ℕ) (f : α → Job Bool) : List α → Job (Option α × List α)
  | [] => ⟨(none,[]),unit⟩
  | x::xs =>
    let a := f x
    if a.out then ⟨(some x,xs),together a.cost (fixed (w+1))⟩
    else
      let b := seek w f xs
      ⟨(b.out.1,x::b.out.2),together a.cost (together (fixed (w+1)) b.cost)⟩

def seekFee (w d n : ℕ) := n*(d+(w+1))+1

theorem seek_time (f : α → Job Bool) (fee : ∀ x, (f x).cost.time ≤ d) (xs : List α) :
    (seek w f xs).cost.time ≤ seekFee w d xs.length := by
  induction xs with
  | nil => simp [seek,unit,seekFee]
  | cons x xs ih =>
    have := fee x
    rw [seek]
    unfold seekFee at *
    split <;> simp only [together,fixed,List.length_cons,Nat.succ_mul] <;> omega

variable [DecidableEq α]

def restAfter (xs : List α) : Option α → List α
  | none => xs
  | some x => xs.erase x

theorem seek_out (w : ℕ) (f : α → Job Bool) (xs : List α) :
    let z := xs.find? (fun x => (f x).out)
    (seek w f xs).out = (z,restAfter xs z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [seek,List.find?_cons]
    cases h : (f x).out with
    | true => simp [restAfter]
    | false =>
      simp only [Bool.false_eq_true,ite_false,ih]
      cases e : xs.find? (fun x => (f x).out) with
      | none => rfl
      | some y =>
        have ne : x ≠ y := by
          rintro rfl
          have hit := List.find?_some e
          exact Bool.false_ne_true (h.symm.trans hit)
        simp [restAfter,List.erase_cons_tail,ne]

def greedy (w : ℕ) (f : α → α → Job Bool) :
    ℕ → List α → Job (List (Component α))
  | 0,_ | _+1,[] => ⟨[],unit⟩
  | k+1,x::xs =>
    let z := seek w (f x) xs
    let r := greedy w f k z.out.2
    let c := match z.out.1 with
      | none => Component.single x
      | some y => Component.pair x y
    ⟨c::r.out,together z.cost (together (fixed (2*w+2)) r.cost)⟩

def greedyFee (w d n k : ℕ) := k*(seekFee w d n+(2*w+2))+1

theorem greedy_ok (f : α → α → Job Bool) (link : α → α → Bool)
    (val : ∀ x y, (f x y).out = link x y) (fee : ∀ x y, (f x y).cost.time ≤ d)
    (xs : List α) (sz : xs.length ≤ k) (cap : k ≤ n) :
    (greedy w f k xs).out = group link k xs ∧
    (greedy w f k xs).cost.time ≤ greedyFee w d n k := by
  induction k generalizing xs with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sz)
    subst xs
    exact ⟨rfl,Nat.le_add_left ..⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨rfl,Nat.le_add_left ..⟩
    | cons x xs =>
      rw [List.length_cons] at sz
      have e := seek_out w (f x) xs
      simp only [val] at e
      have v : (seek w (f x) xs).cost.time ≤ seekFee w d n :=
        (seek_time _ (fee x) xs).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : xs.length ≤ n)) _)
      have l : (restAfter xs (xs.find? (link x))).length ≤ k := by
        cases xs.find? (link x) with
        | none => exact Nat.le_of_succ_le_succ sz
        | some y => exact List.length_erase_le.trans (Nat.le_of_succ_le_succ sz)
      obtain ⟨a,b⟩ := ih _ l (by omega)
      simp only [greedy,e,together,fixed,a]
      constructor
      · rw [group]
        cases xs.find? (link x) <;> rfl
      · unfold greedyFee at *
        rw [Nat.succ_mul k]
        apply le_trans (Nat.add_le_add v (Nat.add_le_add_left b _))
        omega

theorem partition_cost (f : α → α → Job Bool) (link : α → α → Bool)
    (val : ∀ x y, (f x y).out = link x y) (fee : ∀ x y, (f x y).cost.time ≤ d)
    (xs : List α) (sz : xs.length ≤ n) :
    (greedy w f xs.length xs).out = partition link xs ∧
    (greedy w f xs.length xs).cost.time ≤ greedyFee w d n n := by
  have h := greedy_ok (w := w) f link val fee xs le_rfl sz
  exact ⟨h.1,h.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ sz) _)⟩

end PolyspacePoset.Volume
