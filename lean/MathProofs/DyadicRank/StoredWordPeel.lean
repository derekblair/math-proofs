import MathProofs.DyadicRank.StoredWordHeads

/-! Mark and consume exactly the heads at the current minimum.
For a nonempty row one comparison gives both decisions. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
variable {I : Type} {n : ℕ}

def test (j : Fin n) : List (Fin n) → Bool × ℕ
  | [] => (false,0)
  | x::_ => atMost x j

theorem test_le (j : Fin n) (xs : List (Fin n)) : (test j xs).2 ≤ width n := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs => exact (congrArg Prod.snd (atMost_spec x j)).le

theorem test_hit (R : I → Finset (Fin n)) (j : Fin n) (js : List (Fin n))
    (hl : ∀ y ∈ js, j ≤ y) (hn : j ∉ js) (i : I) :
    (test j (pending R (j::js) i)).1 = decide (j ∈ R i) := by
  by_cases hi : j ∈ R i
  · simp [pending,hi,test,atMost_spec]
  · have he : pending R (j::js) i = pending R js i := by simp [pending,hi]
    rw [he]
    cases e : pending R js i with
    | nil => simp [test,hi]
    | cons y ys =>
      have hy : y ∈ pending R js i := e.symm ▸ List.mem_cons_self
      have hm := (List.mem_filter.mp hy).1
      have ht : ¬ y ≤ j := fun h => hn ((le_antisymm h (hl y hm)) ▸ hm)
      simp [test,atMost_spec,hi,ht]

def peel [Fintype I] (j : Fin n) (L : I → List (Fin n)) :=
  let v := fun i => test j (L i)
  (univ.filter (fun i => (v i).1 = true),
    (fun i => if (v i).1 then (L i).tail else L i), ∑ i, (v i).2)

theorem peel_spec [Fintype I] (R : I → Finset (Fin n)) (j : Fin n) (js : List (Fin n))
    (hl : ∀ y ∈ js, j ≤ y) (hn : j ∉ js) :
    let a := peel j (pending R (j::js))
    a.1 = StoredPivot.hits R j ∧ a.2.1 = pending R js ∧ a.2.2 ≤ Fintype.card I * width n := by
  dsimp only [peel]
  refine ⟨?_,?_,?_⟩
  · ext i
    simp [StoredPivot.hits,test_hit R j js hl hn]
  · funext i
    rw [test_hit R j js hl hn]
    by_cases hi : j ∈ R i <;> simp [pending,hi]
  · exact (sum_le_sum (fun i _ => test_le j (pending R (j::js) i))).trans_eq
      (by rw [sum_const,card_univ,Nat.nsmul_eq_mul])

end DyadicRank.StoredStream
