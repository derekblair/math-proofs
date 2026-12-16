import MathProofs.PolyspacePoset.Endpoints
import MathProofs.PolyspacePoset.Expansion

/-! Midpoint evaluation with prefix-dependent transition weights.
The prefix passed to the second recursive call is the complete
destination of the first call, including the original offset. -/

namespace PolyspacePoset.Volume

open Finset

variable {α : Type} [DecidableEq α]
abbrev Weight (α : Type) := Finset α → α → ℕ

def path (f : Weight α) (S : Finset α) : List α → ℕ
  | [] => 1
  | x :: xs => f S x * path f (insert x S) xs

theorem path_append (f : Weight α) (S : Finset α) (u v : List α) :
    path f S (u ++ v) = path f S u * path f (S ∪ u.toFinset) v := by
  induction u generalizing S with
  | nil => simp [path]
  | cons x xs ih =>
    simp only [List.cons_append,path,ih,List.toFinset_cons,insert_union,union_insert,Nat.mul_assoc]

variable [PartialOrder α]

noncomputable def interval (f : Weight α) (S Q : Finset α) : ℕ :=
  ∑ w ∈ extensions Q, path f S w

theorem no_extras (Q : Finset α) : words Q ∅ 0 = extensions Q := by
  simpa using full_words (Family.empty Q)

theorem plain_tail {R : Finset α} (hr : R.Nonempty) :
    tails R ∅ 0 ∅ = extensions R := by
  rw [← no_extras]
  ext w
  rw [mem_tails,mem_words]
  constructor
  · intro h
    simpa using h.row
  · intro h
    exact ⟨by simpa using h, first_core hr (by simp) h, by simp⟩

variable [DecidableLT α]

theorem midpoint {Q : Finset α} {d : ℕ} (hd : d < Q.card) (f : Weight α) (S : Finset α) :
    interval f S Q = ∑ L ∈ ideals Q d, interval f S L * interval f (S ∪ L) (Q \ L) := by
  trans ∑ c ∈ packets Q ∅ d 0, path f S (decode c)
  · unfold interval
    rw [← no_extras]
    symm
    exact sum_bij (fun c _ => decode c) (fun _ h => decode_mem (Family.empty Q) h)
      (fun _ h _ h' e => decode_inj (Family.empty Q) h h' e)
      (fun _ hw => by obtain ⟨c,h,e⟩ := decode_surj (Family.empty Q) hd hw; exact ⟨c,h,e⟩)
      (fun _ _ => rfl)
  simp only [packets,sum_sigma,decode,early,filter_empty,empty_sdiff,zero_add,range_one,
    sum_singleton,Nat.zero_sub,powersetCard_zero,no_extras]
  apply sum_congr rfl
  intro L hL
  rw [plain_tail ((mem_ideals.mp hL).rest hd),interval,sum_mul]
  apply sum_congr rfl
  intro u hu
  simp only [interval,mul_sum,path_append,(mem_extensions.mp hu).2.1]

def paths (xs : List α) (f : Weight α) : ℕ → Finset α → Finset α → ℕ
  | 0, _, _ => 1
  | k+1, S, Q =>
    if Q.card = 0 then 1 else if Q.card = 1 then ∑ x ∈ Q, f S x else
      sweep xs Q (Q.card/2) (fun L a =>
        a + paths xs f k S L * paths xs f k (S ∪ L) (Q \ L)) 0

omit [DecidableLT α] in
theorem singleton_interval (f : Weight α) (S : Finset α) (x : α) :
    interval f S {x} = f S x := by
  have e : extensions {x} = {[x]} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro h
      have l := extension_length h
      rw [card_singleton] at l
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp l
      have hy := (mem_extensions.mp h).2.1
      simp at hy
      rw [hy]
    · rintro rfl
      simp [mem_extensions]
  simp [interval,e,path]

theorem paths_correct {xs : List α} (hn : xs.Nodup) (f : Weight α)
    {Q : Finset α} (hq : Q ⊆ xs.toFinset) (S : Finset α) {k : ℕ} (hk : Q.card ≤ k) :
    paths xs f k S Q = interval f S Q := by
  induction k generalizing Q S with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [paths,interval,empty_extensions,path]
  | succ k ih =>
    rw [paths]
    split
    next h =>
      obtain rfl := card_eq_zero.mp h
      simp [interval,empty_extensions,path]
    split
    next h =>
      obtain ⟨x,rfl⟩ := card_eq_one.mp h
      simp [singleton_interval]
    rw [midpoint (d := Q.card/2) (by omega)]
    exact (sweep_sum hn hq _ id
      (fun L => interval f S L * interval f (S ∪ L) (Q \ L))
      (fun L h a => by
        have := h.size
        have := h.balance
        simp only [id,ih (h.sub.trans hq) S (by omega),
          ih (Q := Q \ L) (sdiff_subset.trans hq) (S ∪ L) (by omega)]) 0).trans (Nat.zero_add _)

end PolyspacePoset.Volume
