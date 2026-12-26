import MathProofs.DyadicRank.PanelVote

/-! Reduction, support flags and comparisons for the whole prime ballot.
The generalized inverse itself is accounted for separately. -/
namespace DyadicRank.PanelVote
open Matrix SevenProduct SevenWords Pivot
variable {n b k p : ℕ}

def assess (b k p : ℕ) (A : Sq ℤ n) :=
  let r := fun i j => Bits.reduce b p k (A i j)
  let M := Matrix.of fun i j => (r i j).1
  let z := flags b (Original.rectangle (engine n b p) b p M).1
  (z.1,(∑ i, ∑ j, (r i j).2)+z.2)

def overhead (n b k : ℕ) := n*(n*(4*(b+1)*k)) + n*(n*(b+1))

theorem assess_ok [Fact p.Prime] (hp : p ≤ 2^b) (A : Sq ℤ n)
    (ha : ∀ i j, (A i j).natAbs < 2^k) :
    assess b k p A = (trial b k p A,overhead n b k) := by
  let M := over (ZMod p) A
  have e : (Matrix.of fun i j => (Bits.reduce b p k (A i j)).1) = words M := by
    ext i j
    rw [of_apply,Bits.reduce_spec _ hp _ _ (ha i j)]
    rfl
  have h (i j) : words (Original.back M) i j < 2^b :=
    (ZMod.val_lt _).trans_le hp
  apply Prod.ext
  · exact flags_eq _ _
  · simp only [assess,e,Original.rectangle_ok _ (engine_ok hp) hp,flags_cost _ h]
    simp only [
      Bits.reduce_spec _ hp _ _ (ha _ _),overhead,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]

def run (b k : ℕ) (A : Sq ℤ n) : List ℕ → Finset (Fin n) × ℕ
  | [] => (∅,0)
  | p::ps =>
    let x := assess b k p A
    let y := run b k A ps
    let z := compareRows x.1 y.1
    (z.1,x.2+z.2+y.2)

theorem run_ok (A : Sq ℤ n) (ha : ∀ i j, (A i j).natAbs < 2^k)
    (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ p ≤ 2^b) :
    run b k A ps = (winner b k A ps,ps.length*(overhead n b k+(2*n+1)*width n)) := by
  induction ps with
  | nil => simp [run,winner]
  | cons p ps ih =>
    obtain ⟨hq,hb⟩ := hp p List.mem_cons_self
    let : Fact p.Prime := ⟨hq⟩
    simp only [run,assess_ok hb A ha,ih (fun q h => hp q (List.mem_cons_of_mem _ h)),
      compareRows_ok,winner,List.length_cons,Nat.succ_mul]
    exact Prod.ext rfl (Nat.add_comm _ _)

end DyadicRank.PanelVote
