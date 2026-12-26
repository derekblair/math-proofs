import BinaryEightStates

namespace BinaryEightStates
open FiniteCountingProducts
open scoped BigOperators

def row (w : List Bool) (i : State) : ℕ := word matrix w start i
def unchosen (w : List Bool) : ℕ := row w 0+row w 1
def waiting (w : List Bool) : ℕ := row w 2+row w 3+row w 4+row w 5+row w 6

theorem row_extend (w : List Bool) (b : Bool) (i : State) :
    row (w ++ [b]) i = ∑ j : State, row w j * matrix b j i := by
  unfold row
  rw [word_append,word_cons,word_nil,mul_one,Matrix.mul_apply]

set_option maxHeartbeats 1000000 in
/-- In one more literal bit, at most one new waiting choice is spawned by
each unchosen path. Each existing waiting path can finish at most once. -/
theorem extend_budgets (w : List Bool) (b : Bool) :
    unchosen (w++[b]) = unchosen w ∧
    waiting (w++[b]) ≤ waiting w+unchosen w ∧
    row (w++[b]) done ≤ row w done+waiting w := by
  cases b <;>
    simp [unchosen,waiting,row_extend,Fin.sum_univ_succ,matrix,next,done] <;> omega

/-- The accepting score of the actual eight-state binary NFA is bounded by
the number of unordered pairs of positions, hence is globally quadratic. -/
theorem accepting_count_bound (w : List Bool) :
    unchosen w=1 ∧ waiting w≤w.length ∧ row w done≤w.length.choose 2 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    obtain ⟨hu,hw,hf⟩ := extend_budgets w b
    rw [hu,ih.1,List.length_append,List.length_singleton]
    refine ⟨rfl,by omega,?_⟩
    have hchoose : (w.length+1).choose 2 = w.length+w.length.choose 2 := by
      rw [show (2:ℕ)=1+1 by rfl,Nat.choose_succ_succ',Nat.choose_one_right]
    rw [hchoose]
    omega

#print axioms accepting_count_bound
end BinaryEightStates
