import MathProofs.SparseEditRootedTraces.Mixed

/-! The majority profile can be found by one pass of pair cancellation.
Neither the short profile of the base nor the edited vertices are inputs. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V α : Type*}

section
variable [DecidableEq α]

def vote (f : V → α) (init : α) : List V → α × ℕ
  | [] => (init, 0)
  | x :: xs =>
    let (w, k) := vote f init xs
    if k = 0 then (f x, 1) else if f x = w then (w, k+1) else (w, k-1)

theorem vote_bound (f : V → α) (init m : α) (xs : List V) :
    let (w, k) := vote f init xs
    let c := xs.countP (fun x => decide (f x = m))
    if w = m then 2*c ≤ xs.length + k else 2*c + k ≤ xs.length := by
  induction xs with
  | nil => simp [vote]
  | cons x xs ih =>
    rw [vote, List.countP_cons, List.length_cons]
    cases hv : vote f init xs with
    | mk w k =>
      rw [hv] at ih
      simp only [decide_eq_true_eq] at *
      split_ifs at * <;> simp_all <;> omega

theorem vote_majority [Fintype V] [DecidableEq V] (f : V → α) (init m : α)
    (hm : Fintype.card V < 2 * (univ.filter fun x => f x = m).card) :
    (vote f init univ.toList).1 = m := by
  have hi := vote_bound f init m univ.toList
  let p := fun x => decide (f x = m)
  have hc : univ.toList.countP p = (univ.filter fun x => f x = m).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_toList univ).filter p), List.toFinset_filter]
    simp [p]
  unfold p at hc
  cases hv : vote f init univ.toList with
  | mk w k =>
    rw [hv] at hi
    simp only [hc, length_toList, card_univ] at hi
    split at hi
    · assumption
    · omega
end

variable [LinearOrder V] [Fintype V]

def fingerprint (G : Graph V) (a : ℕ) : Profile V a := fun x t =>
  let h := t.val+1
  ∑ y ∈ adj G x, join G (h/2) (h-h/2) (x,y) (x,y)

theorem fingerprint_eq (G : Graph V) (a : ℕ) :
    fingerprint G a = actual G a := by
  funext x t
  simp only [fingerprint, join_eq, Nat.add_sub_of_le (Nat.div_le_self _ 2), actual, rooted]

def modal (G : Graph V) (a : ℕ) :=
  (vote (fingerprint G a) (fun _ => 0) univ.toList).1

def visible (G : Graph V) (a : ℕ) :=
  G.filter fun e => fingerprint G a e.1 ≠ modal G a ∧ fingerprint G a e.2 ≠ modal G a

structure ModalPromise (G B : Graph V) (a : ℕ) (r : V) : Prop where
  majority : Fintype.card V < 2 * (univ.filter fun x => actual G a x = actual B a r).card
  exposed : ∀ e ∈ G \ B, actual G a e.1 ≠ actual B a r ∧ actual G a e.2 ≠ actual B a r

theorem visible_covers {G B : Graph V} {a : ℕ} {r : V} (hp : ModalPromise G B a r) :
    G \ B ⊆ visible G a := by
  have hm : modal G a = actual B a r := by
    rw [modal, fingerprint_eq]
    exact vote_majority _ _ _ hp.majority
  intro e he
  rw [visible, hm, fingerprint_eq]
  exact mem_filter.mpr ⟨(mem_sdiff.mp he).1, hp.exposed e he⟩

end
end SparseEdit
