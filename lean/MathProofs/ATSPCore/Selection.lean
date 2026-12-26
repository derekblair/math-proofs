import MathProofs.ATSPCore.Combine

/-! Balanced splitting. The charge per generator node allows a full
mask scan, one mask update and unary demand/supply counters, even
when the branch will immediately be pruned. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {V : Type} {b t s : ℕ} (c : Arithmetic b)

def maskFee (n : ℕ) := 6*n+6
def splitFee (n b : ℕ) := maskFee n + unitCost b

def select (n : ℕ) : List V → ℕ → (Finset V → Run (Scalar b)) → Run (Scalar b)
  | _, 0, f => Run.pre (maskFee n) (maskFee n) (f ∅)
  | [], _+1, _ => Run.pre (maskFee n) (maskFee n) (literal b none)
  | x::l, k+1, f => Run.pre (maskFee n) (maskFee n)
    (if k ≤ l.length then
      joinNet c.least (select n l (k+1) f) (select n l k (fun A => f (insert x A)))
    else literal b none)

lemma select_bill (n : ℕ) {l : List V} (nd : l.Nodup)
    (k : ℕ) (f : Finset V → Run (Scalar b)) (g : Finset V → Option ℤ)
    (h : ∀ A ⊆ l.toFinset, A.card = k → Models (f A) (g A) t s) :
    Models (select c n l k f) (Stream.choose l k g)
      (Stream.nodes l.length k * splitFee n b + l.length.choose k * t)
      ((l.length+1)*splitFee n b+s) := by
  have small : b+2 ≤ unitCost b := by unfold unitCost; omega
  induction l generalizing k f g with
  | nil =>
    cases k with
    | zero =>
      rw [select,Stream.choose]
      apply ((h ∅ (empty_subset _) rfl).pre ..).mono <;>
        simp only [List.length_nil,Stream.nodes,Nat.choose_zero_right,zero_add,one_mul,splitFee] <;> omega
    | succ k =>
      rw [select,Stream.choose]
      apply ((missing_ok b).pre ..).mono <;>
        simp only [List.length_nil,Stream.nodes,zero_add,one_mul,splitFee] <;> omega
  | cons x l ih =>
    cases k with
    | zero =>
      rw [select,Stream.choose,Stream.nodes,Nat.choose_zero_right,one_mul,one_mul]
      apply ((h ∅ (empty_subset _) rfl).pre ..).mono
      · unfold splitFee; omega
      rw [Nat.succ_mul]; unfold splitFee; omega
    | succ k =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
      rw [List.toFinset_cons] at h
      rw [select,Stream.choose,List.length_cons,Stream.nodes]
      by_cases ok : k ≤ l.length
      · simp only [ok,ite_true]
        have a := ih hl (k+1) f g (fun A hA => h A (hA.trans (subset_insert ..)))
        have d := ih hl k (fun A => f (insert x A)) (fun A => g (insert x A)) (by
          intro A hA eq
          have hx' : x ∉ A := fun hv => hx (List.mem_toFinset.mp (hA hv))
          exact h _ (insert_subset_insert x hA) (by rw [card_insert_of_notMem hx',eq]))
        apply ((a.best d c).pre ..).mono
        · rw [Nat.choose_succ_succ,add_mul,add_mul,add_mul,one_mul]
          rw [Nat.succ_eq_add_one k]
          simp only [splitFee,unitCost]
          omega
        rw [Nat.succ_mul (l.length+1),max_self]
        unfold splitFee unitCost
        omega
      simp only [ok,ite_false]
      apply ((missing_ok b).pre ..).mono
      · rw [one_mul]; unfold splitFee; omega
      rw [Nat.succ_mul (l.length+1)]
      unfold splitFee
      omega

theorem select_bound (n : ℕ) (S : Finset V) (k : ℕ)
    (f : Finset V → Run (Scalar b)) (g : Finset V → Option ℤ)
    (h : ∀ A ⊆ S, A.card = k → Models (f A) (g A) t s) :
    Models (select c n S.toList k f) (Word.best (S.powersetCard k) g)
      (Stream.nodes S.card k * splitFee n b + S.card.choose k * t)
      ((S.card+1)*splitFee n b+s) := by
  simpa only [length_toList,Stream.choose_eq] using
    select_bill c n (nodup_toList S) k f g (by rwa [toList_toFinset])

end ATSPCore.Circuit
