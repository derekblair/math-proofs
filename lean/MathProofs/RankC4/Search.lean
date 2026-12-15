import MathProofs.RankC4.Rectangles
import MathProofs.RankC4.Recovery

/-! Recover one rectangle from the row totals. Once a participating
row is fixed, each other list is filtered against that one row. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [LinearOrder X] [LinearOrder Y] (A : Adj X Y)

def partners (i : X) := univ.filter fun k => i ≠ k ∧ 1 < (common A i k).card

omit [LinearOrder Y] in
lemma partner_exists (i : X) (h : 0 < load A i) : (partners A i).Nonempty := by
  unfold load at h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  split at hk
  next hi =>
    refine ⟨k, mem_filter.mpr ⟨mem_univ _,hi,?_⟩⟩
    by_contra! hc
    exact hk (by simp [fall, Nat.sub_eq_zero_of_le hc])
  next => contradiction

def locate (f : X → ℕ) : Option (Box X Y) :=
  let active := univ.filter fun i => 0 < f i
  if hi : active.Nonempty then
    let i := active.min' hi
    if hk : (partners A i).Nonempty then
      let k := (partners A i).min' hk
      let c := common A i k
      if hc : c.Nonempty then some ((i,k),c.min' hc,c.max' hc) else none
    else none
  else none

theorem located :
    match locate A (load A) with
    | none => (∑ i, load A i) = 0
    | some q => Valid A q := by
  unfold locate
  dsimp only
  let active := univ.filter fun i => 0 < load A i
  by_cases hi : active.Nonempty
  · rw [dite_eq_left hi]
    let i := active.min' hi
    have hp := partner_exists A i (mem_filter.mp (active.min'_mem hi)).2
    rw [dite_eq_left hp]
    let k := (partners A i).min' hp
    obtain ⟨hne,hc⟩ := (mem_filter.mp ((partners A i).min'_mem hp)).2
    have h : (common A i k).Nonempty := card_pos.mp (Nat.zero_lt_of_lt hc)
    rw [dite_eq_left h]
    obtain ⟨hj,hj'⟩ := mem_common.mp ((common A i k).min'_mem h)
    obtain ⟨hl,hl'⟩ := mem_common.mp ((common A i k).max'_mem h)
    exact ⟨hne, ((common A i k).min'_lt_max'_of_card hc).ne, hj',hj,hl',hl⟩
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro i _
    exact Nat.eq_zero_of_not_pos (fun h => hi ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

variable [Fintype Y]

def totals (K : Type) [Field K] [Fintype K] (A : Adj X Y) : X → ℕ :=
  let b := (recover K A).last
  if large b then load A else b.counts

theorem totals_eq (K : Type) [Field K] [Fintype K] :
    totals K A = load A := by
  unfold totals
  dsimp only
  split
  · rfl
  next h => exact Frame.counts_eq _ A ((recovered K A).complete.resolve_left h)

/-- The count is the number of (unoriented) copies. A positive answer
contains a literal tuple of input vertices. -/
def solve (K : Type) [Field K] [Fintype K] (A : Adj X Y) : ℕ × Option (Box X Y) :=
  let f := totals K A
  let c := (∑ i, f i) / 4
  (c, if c = 0 then none else locate A f)

def Reports {T : Type} (s : Finset T) (r : ℕ × Option T) : Prop :=
  r.1 = s.card ∧ (r.2 = none ↔ s = ∅) ∧ ∀ q, r.2 = some q → q ∈ s

/-- Sort both pairs for the output. -/
def sortBox (q : Box X Y) : Box X Y :=
  ((min q.1.1 q.1.2, max q.1.1 q.1.2),min q.2.1 q.2.2, max q.2.1 q.2.2)

theorem sort_mem (q : Box X Y) (h : Valid A q) : sortBox q ∈ rectangles A := by
  rcases q with ⟨⟨i,k⟩,j,l⟩
  simp only [Valid] at h
  rcases lt_or_gt_of_ne h.1 with a|a <;> rcases lt_or_gt_of_ne h.2.1 with b|b <;>
    simp only [mem_rectangles, sortBox, Valid, min_def, max_def] <;> split_ifs <;> grind

def answer (K : Type) [Field K] [Fintype K] (A : Adj X Y) :=
  let r := solve K A
  (r.1, r.2.map sortBox)

theorem correct (K : Type) [Field K] [Fintype K] :
    Reports (rectangles A) (answer K A) := by
  have hn : (∑ i, load A i) / 4 = (rectangles A).card := by rw [load_sum]; omega
  simp only [answer, solve, totals_eq, hn, Reports]
  by_cases h : (rectangles A).card = 0
  · simp [card_eq_zero.mp h]
  have e := located A
  cases he : locate A (load A) with
  | none =>
    rw [he] at e
    change (∑ i, load A i) = 0 at e
    omega
  | some q =>
    rw [he] at e
    have hs := sort_mem A q e
    simp [h, -mem_rectangles, hs, show rectangles A ≠ ∅ from mt card_eq_zero.mpr h]

end RankC4
