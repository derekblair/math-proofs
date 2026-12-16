import MathProofs.PolyspacePoset.Profile
import Mathlib.Data.Multiset.Lattice

/-! In a single outer visit, build a bank of tables for each side.
Changing the deleted tag never changes the candidate count of a core.
Both banks survive until the join, then the next ideal reuses their space. -/

namespace PolyspacePoset

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {P Q : Finset α} {xs : List α} {n : ℕ}

theorem same_core_work (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (fuel : ℕ) (A B : Finset α) :
    work xs fuel Q A = work xs fuel Q B := by
  induction fuel generalizing Q A B with
  | zero => rfl
  | succ fuel ih =>
    by_cases big : 2 ≤ Q.card
    · rw [work_split hn hq big,work_split hn hq big]
      refine congrArg (_ + ·) (sum_congr rfl fun L hl => ?_)
      exact congrArg₂ (· + ·) (ih ((mem_ideals.mp hl).sub.trans hq) _ _)
        (ih (sdiff_subset.trans hq) _ _)
    · rw [work,work,walk,walk]
      split
      · rfl
      · rw [ite_eq_left (show Q.card = 1 by omega),ite_eq_left (show Q.card = 1 by omega)]
        rfl

abbrev Bank (α : Type*) := Multiset (α × Grid α × ℕ × ℕ)

def bank (n : ℕ) (xs : List α) (P : Finset α) : Bank α :=
  let A := maxima P
  let Q := P \ A
  A.val.map fun z => (z,walk (measured binRules (frameBits n)) xs Q.card Q (A.erase z))

def bankWork (t : Bank α) : ℕ := (t.map fun p => p.2.2.1).sum

def bankPeak (t : Bank α) : ℕ := (t.map fun p => p.2.2.2).sup

def bankEnds (P : Finset α) (t : Bank α) (g : Option α → ℕ → ℕ) : ℕ :=
  if P = ∅ then g none 0 else
    let A := maxima P
    (t.map fun p => terminal p.1 (readBins (P \ A) (A.erase p.1) p.2.1)
      A.card (fun u => g (some p.1) u.2.2)).sum

theorem bank_ends (n : ℕ) (xs : List α) (P : Finset α) (g : Option α → ℕ → ℕ) :
    bankEnds P (bank n xs P) g = ends xs P g := by
  unfold bankEnds ends
  split
  · rfl
  simp only [bank,Multiset.map_map,Function.comp_apply]
  let A := maxima P
  let Q := P \ A
  change (∑ z ∈ A, terminal z (readBins Q (A.erase z)
    (walk (measured binRules (frameBits n)) xs Q.card Q (A.erase z)).1)
    A.card (fun u => g (some z) u.2.2)) = _
  refine sum_congr rfl fun z _ => ?_
  rw [(measured_spec ..).1]
  rfl

theorem bank_work (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (n : ℕ) :
    bankWork (bank n xs P) = (maxima P).card * topWork xs P := by
  simp only [bankWork,bank,Multiset.map_map,Function.comp_apply]
  let A := maxima P
  let Q := P \ A
  change (∑ z ∈ A, (walk (measured binRules (frameBits n)) xs Q.card Q
    (A.erase z)).2.1) = _
  apply sum_const_nat
  intro z _
  rw [(measured_spec ..).2.1]
  exact same_core_work hn (sdiff_subset.trans hp) _ _ _

theorem bank_peak (xs : List α) (hp : P.card ≤ n) :
    bankPeak (bank n xs P) ≤ (n+1) * frameBits n := by
  apply Multiset.sup_le.mpr
  intro b hb
  obtain ⟨p,hp',rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hp'
  have h := (card_le_card (sdiff_subset (s := P) (t := maxima P))).trans hp
  exact (measured_spec ..).2.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1))

def bankStep (n : ℕ) (xs : List α) (P : Finset α) (g : ℕ → ℕ)
    (I : Finset α) (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let l := bank n xs I
  let r := bank (α := αᵒᵈ) n xs (P \ I)
  let v := bankEnds I l fun x b => bankEnds (α := αᵒᵈ) (P \ I) r fun y c =>
    g (b+c+boundary x y)
  (a.1 + v, a.2.1 + (bankWork l + bankWork r),
    max a.2.2 (outerBits n + max (bankPeak l) (bankPeak r)))

def runBins (labels : List α) (g : ℕ → ℕ) : ℕ × ℕ × ℕ :=
  let P := labels.toFinset
  let n := P.card
  sweep labels.dedup P (n/2) (bankStep n labels.dedup P g) (0,2^n,outerBits n)

theorem run_value (labels : List α) (g : ℕ → ℕ) :
    (runBins labels g).1 = ∑ w ∈ extensions labels.toFinset, g (bumps w) := by
  rw [← aggregate_correct]
  unfold aggregate runBins
  apply sweep_map _ _ _ (fun a : ℕ × ℕ × ℕ => a.1)
  intro I a
  simp only [bankStep,bank_ends]
  apply congrArg (a.1 + ·)
  apply congrArg (ends labels.dedup I)
  funext x b
  exact bank_ends (α := αᵒᵈ) _ labels.dedup (labels.toFinset \ I) (fun y c =>
    g (b+c+boundary x y))

def peakBits (n : ℕ) := outerBits n + (n+1)*frameBits n

theorem run_peak (labels : List α) (g : ℕ → ℕ) :
    (runBins labels g).2.2 ≤ peakBits labels.toFinset.card := by
  let P := labels.toFinset
  let n := P.card
  apply sweep_invariant labels.dedup P (n/2) (fun a : ℕ × ℕ × ℕ => a.2.2 ≤ peakBits n)
    (bankStep n labels.dedup P g)
  · intro I hi a ha
    apply max_le ha
    exact Nat.add_le_add_left (max_le (bank_peak _ (card_le_card hi.sub))
      (bank_peak (α := αᵒᵈ) _ (card_le_card sdiff_subset))) _
  · exact Nat.le_add_right ..

theorem run_work (labels : List α) (g : ℕ → ℕ) :
    (runBins labels g).2.1 ≤ (labels.toFinset.card+1) * totalWork labels := by
  let P := labels.toFinset
  let n := P.card
  let xs := labels.dedup
  have hn : xs.Nodup := List.nodup_dedup _
  have hp : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  let cost := fun I : Finset α => (maxima I).card * topWork xs I +
    (maxima (α := αᵒᵈ) (P \ I)).card * topWork (α := αᵒᵈ) xs (P \ I)
  let price := fun I : Finset α => topWork xs I + topWork (α := αᵒᵈ) xs (P \ I)
  have inc (I) (hi : Ideal P I (n/2)) (a : ℕ × ℕ × ℕ) :
      (bankStep n xs P g I a).2.1 = a.2.1 + cost I := by
    exact congrArg (a.2.1 + ·) (congrArg₂ (· + ·) (bank_work hn (hi.sub.trans hp) n)
      (bank_work (α := αᵒᵈ) (P := P \ I) (xs := xs) hn (sdiff_subset.trans hp) n))
  have eq : (runBins labels g).2.1 = 2^n + ∑ I ∈ ideals P (n/2), cost I :=
    sweep_sum hn hp _ (fun a : ℕ × ℕ × ℕ => a.2.1) cost inc (0,2^n,outerBits n)
  have base : totalWork labels = 2^n + ∑ I ∈ ideals P (n/2), price I :=
    sweep_sum hn hp (fun I a => a + price I) id price (fun _ _ _ => rfl) (2^n)
  rw [eq,base,Nat.mul_add,mul_sum]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (sum_le_sum fun I hi => ?_)
  have left : (maxima I).card ≤ n := card_le_card ((filter_subset ..).trans (mem_ideals.mp hi).sub)
  have right : (maxima (α := αᵒᵈ) (P \ I)).card ≤ n :=
    card_le_card ((filter_subset ..).trans sdiff_subset)
  unfold price
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (left.trans (Nat.le_succ _)))
    (Nat.mul_le_mul_right _ (right.trans (Nat.le_succ _)))

theorem run_bound (labels : List α) (g : ℕ → ℕ) :
    let n := labels.toFinset.card
    ((runBins labels g).2.1 : ℚ) ≤ 5*(n+1 : ℚ)^7 * (24889/10000 : ℚ)^n := by
  intro n
  have h := Nat.cast_le (α := ℚ) |>.mpr (run_work labels g)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (totalWork_bound labels) (by positivity)).trans
  dsimp only [n]
  exact le_of_eq (by ring)

end PolyspacePoset
