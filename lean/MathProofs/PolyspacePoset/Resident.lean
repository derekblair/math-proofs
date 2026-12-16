import MathProofs.PolyspacePoset.Histogram

/-! Stored keys and partial accumulators. A checkpoint is the result
at a leaf boundary in the actual include/exclude scan. The invariant
includes every update, even when the remaining suffix is empty. -/

namespace PolyspacePoset

open Finset

variable {α β : Type} [DecidableEq α]

inductive Checkpoint (step : Finset α → β → β) :
    List α → Finset α → β → β → Prop where
  | before (ys S b) : Checkpoint step ys S b b
  | after (ys S b) : Checkpoint step ys S b (scan step ys S b)
  | left {x ys S b t} : Checkpoint step ys S b t → Checkpoint step (x::ys) S b t
  | right {x ys S b t} :
      Checkpoint step ys (insert x S) (scan step ys S b) t → Checkpoint step (x::ys) S b t

theorem scan_growth (v : β → ℕ) {step : Finset α → β → β}
    (h : ∀ S b, v b ≤ v (step S b)) (ys : List α) (S : Finset α) (b : β) :
    v b ≤ v (scan step ys S b) := by
  induction ys generalizing S b with
  | nil => exact h S b
  | cons x ys ih => exact (ih S b).trans (ih (insert x S) _)

theorem Checkpoint.le {step : Finset α → β → β} {ys : List α} {S : Finset α} {b t : β}
    (c : Checkpoint step ys S b t) (v : β → ℕ) (h : ∀ L a, v a ≤ v (step L a)) :
    v t ≤ v (scan step ys S b) := by
  induction c with
  | before => exact scan_growth v h ..
  | after => exact le_rfl
  | left _ ih => rw [scan]; exact ih.trans (scan_growth v h ..)
  | right _ ih => exact ih

theorem Checkpoint.invariant {step : Finset α → β → β} {ys : List α} {S : Finset α} {b t : β}
    (c : Checkpoint step ys S b t) (P : β → Prop) (h : ∀ L a, P a → P (step L a))
    (hb : P b) : P t := by
  have keep (ls : List α) (L : Finset α) (a : β) (ha : P a) : P (scan step ls L a) :=
    scan_invariant P step (Q := ls.toFinset ∪ L) (fun K _ => h K) subset_union_left
      subset_union_right ha
  induction c with
  | before => exact hb
  | after => exact keep _ _ _ hb
  | left _ ih => exact ih hb
  | right _ ih => exact ih (keep _ _ _ hb)

variable {Q A : Finset α} {xs : List α} {n fuel : ℕ}

def Shaped (Q A : Finset α) (t : Grid α) : Prop := ∃ g, t = cache (domain Q A) g

def Fits (n : ℕ) (Q A : Finset α) (t : Grid α) : Prop :=
  t.card ≤ (n+1)^4 ∧ ∀ p ∈ t, p.1 ∈ domain Q A ∧ p.2 ≤ limit n

theorem shaped_fits {t : Grid α} (ht : Shaped Q A t) (hn : Q.card + A.card ≤ n)
    (h : ∀ p ∈ domain Q A, lookup t p ≤ limit n) : Fits n Q A t := by
  obtain ⟨g,rfl⟩ := ht
  refine ⟨(cache_cells ..).le.trans (grid_card hn),?_⟩
  intro p hp
  obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hp
  change k ∈ domain Q A at hk
  exact ⟨hk,(cache_hit hk g).symm.le.trans (h k hk)⟩

variable [PartialOrder α] [DecidableLT α]

theorem walk_shape (xs : List α) (fuel : ℕ) (Q A : Finset α) :
    Shaped Q A (walk binRules xs fuel Q A) := by
  cases fuel with
  | zero => rw [walk]; exact ⟨_,rfl⟩
  | succ fuel =>
    rw [walk]
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    exact sweep_invariant _ _ _ (Shaped Q A) _ (fun _ _ _ _ => ⟨_,rfl⟩) ⟨_,rfl⟩

theorem walk_fits (hx : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A)
    (hf : Q.card ≤ fuel) (hn : Q.card + A.card ≤ n) :
    Fits n Q A (walk binRules xs fuel Q A) := by
  apply shaped_fits (walk_shape ..) hn
  intro p hp
  rw [walk_bins hx hq f hf _ hp]
  exact score_bin_bound hn _ _

def visit (xs : List α) (fuel : ℕ) (Q A : Finset α) (L : Finset α) (b : Grid α) : Grid α :=
  if test Q (Q.card/2) L then binRules.step (walk binRules xs fuel) Q A L b else b

theorem checkpoint_fits (hx : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A)
    (big : 2 ≤ Q.card) (hf : Q.card ≤ fuel+1) (hn : Q.card + A.card ≤ n)
    {t : Grid α} (c : Checkpoint (visit xs fuel Q A) (xs.filter (· ∈ Q)) ∅
      (binRules.start Q A) t) : Fits n Q A t := by
  have shape : Shaped Q A t := by
    apply c.invariant (Shaped Q A) _ ⟨_,rfl⟩
    intro L a ha
    by_cases hL : test Q (Q.card/2) L <;> simp only [visit,hL]
    · exact ⟨_,rfl⟩
    · exact ha
  apply shaped_fits shape hn
  intro p hp
  have grow (L : Finset α) (a : Grid α) : lookup a p ≤ lookup (visit xs fuel Q A L a) p := by
    by_cases hL : test Q (Q.card/2) L <;> simp only [visit,hL]
    · change lookup a p ≤ lookup (binRules.step (walk binRules xs fuel) Q A L a) p
      dsimp only [Rules.step,binRules]
      rw [cache_hit hp]
      exact Nat.le_add_right ..
    · exact le_rfl
  have h := walk_bins hx hq f hf p hp
  rw [walk,ite_eq_right (by omega),ite_eq_right (by omega)] at h
  exact (c.le (fun a => lookup a p) grow).trans (h.le.trans (score_bin_bound hn _ _))

theorem bank_fits (hx : xs.Nodup) (hq : Q ⊆ xs.toFinset) (hn : Q.card ≤ n) :
    (bank n xs Q).card ≤ n ∧
    ∀ p ∈ bank n xs Q, Fits n (Q \ maxima Q) ((maxima Q).erase p.1) p.2.1 := by
  have sub : maxima Q ⊆ Q := filter_subset _ _
  constructor
  · rw [bank,Multiset.card_map]
    exact (card_le_card sub).trans hn
  intro p hp
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hp
  let A := maxima Q
  let S := Q \ A
  have e : S.card + A.card = Q.card := card_sdiff_add_card_eq_card sub
  have le : S.card + (A.erase z).card ≤ n :=
    (Nat.add_le_add_left (card_le_card (erase_subset ..)) _).trans (e.le.trans hn)
  change Fits n S (A.erase z)
    (walk (measured binRules (frameBits n)) xs S.card S (A.erase z)).1
  rw [(measured_spec ..).1]
  exact walk_fits hx (sdiff_subset.trans hq)
    ((top_family Q).restrict (Subset.refl _) (erase_subset ..)) (le_refl _) le

end PolyspacePoset
