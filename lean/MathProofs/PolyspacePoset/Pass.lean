import MathProofs.PolyspacePoset.Terminals

/-! The outer scan. The accumulator is one word. The running time is
additive across ideals and the live space is the maximum visit plus
the suspended scan. The filter prepays all candidates at initialization. -/

namespace PolyspacePoset.Machine

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {P : Finset α} {xs : List α} {n : ℕ}

theorem positive_work (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (fuel : ℕ) (A : Finset α) :
    0 < work xs fuel P A := by
  cases fuel with
  | zero => change 0 < 2^P.card; positivity
  | succ j =>
    by_cases h : 2 ≤ P.card
    · rw [work_split hn hp h]; positivity
    rw [work,walk]
    split
    · change 0 < 2^P.card; positivity
    rw [ite_eq_left (by omega)]
    change 0 < 2^P.card
    positivity

def passStep (n : ℕ) (xs : List α) (P : Finset α) (g : ℕ → ℕ)
    (I : Finset α) (a : Wire n) : Wire n :=
  let v := joinRun n xs P I g
  ⟨a.out + v.out,reuse a.cost (together unit v.cost)⟩

def reference (xs : List α) (P : Finset α) (g : ℕ → ℕ) (I : Finset α) (a : ℕ × ℕ) :=
  (a.1 + joinValue xs P I g, a.2 + (topWork xs I + topWork (α := αᵒᵈ) xs (P \ I)))

def pass (labels : List α) (g : ℕ → ℕ) : Wire labels.toFinset.card :=
  let P := labels.toFinset
  let xs := labels.dedup
  sweep xs P (P.card/2) (passStep P.card xs P g) (start P.card (lit P.card 0))

def passRate (n : ℕ) := joinTime n 1 1 + 2
def passSpace (n : ℕ) := joinSpace n + 2

def Refines (n : ℕ) (x : Wire n) (b : ℕ × ℕ) : Prop :=
  x.out = (b.1 : Word n) ∧ Within x (passRate n*b.2) (passSpace n)

theorem pass_step (hn : xs.Nodup) (hq : P ⊆ xs.toFinset) {I : Finset α}
    (hp : P.card ≤ n) (hi : I ⊆ P) (g : ℕ → ℕ) {x : Wire n} {b : ℕ × ℕ}
    (h : Refines n x b) :
    Refines n (passStep n xs P g I x) (reference xs P g I b) := by
  let l := topWork xs I
  let r := topWork (α := αᵒᵈ) xs (P \ I)
  have pos : 0 < l := positive_work hn (sdiff_subset.trans (hi.trans hq)) _ _
  obtain ⟨ht,hs⟩ := join_limits hn hq hp hi g
  have e := ht.trans (join_scale (n := n) (k := l+r) (by omega)
    (Nat.le_add_right l r) (Nat.le_add_left r l))
  obtain ⟨hx,tx,sx⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp only [passStep,reference,hx,join_out xs hp hi,Nat.cast_add]
  · change x.cost.time + (1+(joinRun n xs P I g).cost.time) ≤ passRate n * (b.2+(l+r))
    rw [Nat.mul_add]
    apply Nat.add_le_add tx
    rw [passRate,Nat.add_mul]
    omega
  · change max x.cost.live (1+(joinRun n xs P I g).cost.live) ≤ passSpace n
    exact max_le sx (by unfold passSpace; omega)

theorem pass_spec (labels : List α) (g : ℕ → ℕ) :
    let n := labels.toFinset.card
    (pass labels g).out = (aggregate labels g : Word n) ∧
    Within (pass labels g) (passRate n * totalWork labels) (passSpace n) := by
  let P := labels.toFinset
  let xs := labels.dedup
  let n := P.card
  have hn : xs.Nodup := List.nodup_dedup _
  have hp : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  have init : Refines n (start n (lit n 0)) (0,2^n) := by
    refine ⟨rfl,?_,?_⟩
    · change 2^n+1 ≤ (joinTime n 1 1 + 2)*2^n
      rw [Nat.add_mul]
      have : 0 < 2^n := by positivity
      omega
    · change 1+1 ≤ joinSpace n + 2
      omega
  let f := reference xs P g
  let b : ℕ × ℕ := (0,2^n)
  have first : (sweep xs P (n/2) f b).1 = aggregate labels g :=
    sweep_map xs P (n/2) Prod.fst f (fun I a => a + joinValue xs P I g)
      (fun _ _ => rfl) b
  have second : (sweep xs P (n/2) f b).2 = totalWork labels :=
    sweep_map xs P (n/2) Prod.snd f
      (fun I a => a + (topWork xs I + topWork (α := αᵒᵈ) xs (P \ I))) (fun _ _ => rfl) b
  have e := sweep_pair (Q := P) (d := n/2) xs (Refines n) (passStep n xs P g) f
    (fun _ hi _ _ h => pass_step hn hp le_rfl hi.sub g h) init
  change Refines n (pass labels g) (sweep xs P (n/2) f b) at e
  rw [Refines,first,second] at e
  exact e

omit [DecidableLT α] in
theorem answer_lt (P : Finset α) : (extensions P).card < limit P.card := by
  have h := row_le P ∅ 0
  rw [plain_words,union_empty] at h
  exact h.trans_lt (count_bits _)

def bin (labels : List α) (j : ℕ) : Wire labels.toFinset.card :=
  pass labels fun b => if labels.toFinset.card-1-b = j then 1 else 0

theorem bin_spec (labels : List α) (j : ℕ) :
    let n := labels.toFinset.card
    (bin labels j).out.val = ((extensions labels.toFinset).filter fun w => jumps w = j).card ∧
    Within (bin labels j) (passRate n * totalWork labels) (passSpace n) := by
  have t := pass_spec labels (fun b => if labels.toFinset.card-1-b = j then 1 else 0)
  refine ⟨?_,t.2⟩
  rw [bin,t.1,← jumpHistogram,histogram_correct,ZMod.val_natCast_of_lt]
  exact (card_filter_le ..).trans_lt (answer_lt _)

end PolyspacePoset.Machine
