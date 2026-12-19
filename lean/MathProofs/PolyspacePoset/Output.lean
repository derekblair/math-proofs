import MathProofs.PolyspacePoset.Pass

/-! The output stage consumes exactly one computed copy of each bin.
Both final scans are charged for a full tape search at every index. -/

namespace PolyspacePoset.Machine

open Finset

variable {n : ℕ} {α : Type}

def indices (t : Tape ℕ n) : Finset ℕ :=
  (range (n+1)).filter fun j => (fetch t j).out.val > 0

def least (t : Tape ℕ n) : ℕ :=
  if h : (indices t).Nonempty then (indices t).min' h else 0

def finish (t : Tape ℕ n) : Job (ℕ × ℕ) :=
  let s := reduce (range (n+1)) (fetch t)
  ⟨(s.out.val,least t),together s.cost (together s.cost unit)⟩

def finalBudget (n : ℕ) := loop (n+1) (n+2) + (loop (n+1) (n+2)+1)

theorem finish_bound (t : Tape ℕ n) (h : t.card ≤ n+1) :
    localCost (finish t) (finalBudget n) := by
  have b : localCost (reduce (range (n+1)) (fetch t)) (loop (n+1) (n+2)) :=
    reduce_local (card_range _).le (fun _ _ => Nat.add_le_add_right h 1)
  exact Nat.add_le_add b (Nat.add_le_add_right b 1)

theorem write_limits {S : Finset α} {k t s : ℕ} (hk : S.card ≤ k) {f : α → Wire n}
    (hf : ∀ i ∈ S, Within (f i) t s) :
    Within (write S f) (loop k t) (loop k s) := by
  have h : (write S f).cost = (reduce S f).cost := by
    simp only [write,reduce,Multiset.map_map]; rfl
  rw [Within,h]
  exact reduce_bound hk hf

theorem fetch_write {S : Finset ℕ} {f : ℕ → Wire n} {j : ℕ} (hj : j ∈ S) :
    (fetch (write S f).out j).out = (f j).out := by
  simp only [write,fetch,Multiset.map_map]
  change (∑ u ∈ S, if u = j then (f u).out else 0) = _
  simp [hj]

variable [DecidableEq α] [PartialOrder α] [DecidableLT α]

def run (labels : List α) : Job (ℕ × ℕ) :=
  retain (write (range (labels.toFinset.card+1)) (bin labels)) finish

theorem run_correct (labels : List α) :
    (run labels).out = ((extensions labels.toFinset).card,minimumJumps labels) := by
  let n := labels.toFinset.card
  let t := (write (range (n+1)) (bin labels)).out
  have hj (j) (h : j ∈ range (n+1)) :
      (fetch t j).out.val = entry (histogram labels) j := by
    rw [show (fetch t j).out = (bin labels j).out from fetch_write h,read_histogram]
    exact (bin_spec labels j).1
  have hi : indices t = occupied labels := by
    exact filter_congr fun j h => by rw [hj j h]
  have least_eq : least t = minimumJumps labels := by
    have m := minimum_occupied labels
    have mem : minimumJumps labels ∈ indices t := hi.symm ▸ m.1
    rw [least,dite_eq_left (show (indices t).Nonempty from ⟨_,mem⟩)]
    exact le_antisymm (min'_le _ _ mem) (m.2 (hi ▸ min'_mem _ _))
  have total : (reduce (range (n+1)) (fetch t)).out =
      ((extensions labels.toFinset).card : Word n) := by
    rw [← exactCount_correct,← sum_histogram]
    apply reduce_cast
    intro i h
    rw [← hj i h,ZMod.natCast_zmod_val]
  exact Prod.ext (congrArg ZMod.val total |>.trans (ZMod.val_natCast_of_lt (answer_lt _))) least_eq

def runSpace (n : ℕ) := loop (n+1) (passSpace n) + finalBudget n + 1
def runRate (n : ℕ) := loop (n+1) (passRate n) + finalBudget n + 1

theorem work_pos (labels : List α) : 0 < totalWork labels := by
  let P := labels.toFinset
  let xs := labels.dedup
  let price := fun I : Finset α => topWork xs I + topWork (α := αᵒᵈ) xs (P \ I)
  have hp : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  have eq : totalWork labels = 2^P.card + ∑ I ∈ ideals P (P.card/2), price I :=
    sweep_sum (List.nodup_dedup _) hp (fun I s => s + price I) id price (fun _ _ _ => rfl) _
  rw [eq]
  positivity

theorem run_limits (labels : List α) :
    let n := labels.toFinset.card
    Within (run labels) (runRate n * totalWork labels) (runSpace n) := by
  let n := labels.toFinset.card
  let t := write (range (n+1)) (bin labels)
  have h : Within t (loop (n+1) (passRate n * totalWork labels))
      (loop (n+1) (passSpace n)) :=
    write_limits (card_range _).le (fun j _ => (bin_spec labels j).2)
  have size : t.out.card ≤ n+1 := by
    simp only [t,write,Multiset.card_map]
    exact (card_range _).le
  apply within_mono (retain_bound (f := finish) h (local_within (finish_bound _ size))) _ le_rfl
  have pos := work_pos labels
  have a := Nat.le_mul_of_pos_right (n+1+1+finalBudget n+1) pos
  change loop (n+1) (passRate n * totalWork labels) + finalBudget n+1 ≤
    runRate n * totalWork labels
  rw [runRate,loop,loop,← Nat.mul_assoc]
  rw [show (n+1)*passRate n + (n+1) + 1 + finalBudget n + 1 =
    (n+1)*passRate n + (n+1+1+finalBudget n+1) by omega,Nat.add_mul ((n+1)*passRate n)]
  omega

end PolyspacePoset.Machine
