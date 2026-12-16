import MathProofs.DyadicRank.FlatWords
import MathProofs.DyadicRank.Screen

/-! Capture a batch once. The voting procedure has no access to the
graph. All modular calls, including singular trials, are made on the
same fixed-width array and a prefix of the common prime bank. -/
noncomputable section
namespace DyadicRank.Cache
open Finset Arena Sparse Bits PrimeTable
variable {I : Type} [DecidableEq I] [Fintype I]

structure Valid (W : ℕ) (a : I → I → Arena.Sum) : Prop where
  small : ∀ i j, (a i j).value ≤ W
  positive : ∀ i j, 1 ≤ (a i j).reads

def bits (W : ℕ) := Nat.clog 2 (W+1)

def vote (ps : List ℕ) (W : ℕ) (s : Finset I) (data : Words (bits W)) :=
  let t := trials (wordWidth (Fintype.card I) W) (bits W) (matrix s s data)
    (ps.take (request s.card W))
  (t.1.image Subtype.val,t.2)

def square (a : I → I → Arena.Sum) (s : Finset I) := fetch (fun i j : s => a i.val j.val)

theorem vote_eq {W : ℕ} {a : I → I → Arena.Sum} (h : Valid W a) (s : Finset I)
    (n : ℕ) (hn : Fintype.card I ≤ n) :
    vote (bank n W).1 W s (encode (bits W) (square a s)) =
      wordMerge W (fun i j => (a i j).value) s := by
  have ht (i j : s) : (a i.val j.val).value < 2^bits W :=
    (Nat.lt_succ_of_le (h.small _ _)).trans_le (Nat.le_pow_clog (by decide) _)
  unfold vote square
  rw [matrix_eq _ _ ht,bank_eq _ _ _ ((card_le_univ s).trans hn)]
  rfl

theorem vote_size (ps : List ℕ) (W : ℕ) (s : Finset I) (data : Words (bits W)) :
    (vote ps W s data).1.card ≤ s.card := by
  unfold vote
  dsimp only
  exact card_le_card fun i hi => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property

omit [Fintype I] [DecidableEq I] in
theorem square_total (a : I → I → Arena.Sum) (s : Finset I) (g : Arena.Sum → ℕ) :
    total g (square a s) = box a g s s := by
  rw [square,total_eq,box]
  refine Eq.trans ?_ (sum_attach s (fun i => ∑ j ∈ s, g (a i j)))
  exact sum_congr rfl fun i _ => sum_attach s (fun j => g (a i.val j))

omit [Fintype I] [DecidableEq I] in
theorem box_ge {W : ℕ} {a : I → I → Arena.Sum} (h : Valid W a) (s t : Finset I) :
    s.card * t.card ≤ box a Arena.Sum.reads s t := by
  have he : (∑ _i ∈ s, ∑ _j ∈ t, (1:ℕ)) = s.card*t.card := by simp
  exact he.symm.le.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h.positive i j)

end DyadicRank.Cache
