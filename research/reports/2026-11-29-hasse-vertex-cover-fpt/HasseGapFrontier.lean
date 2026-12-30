import HasseGapWindowTest

/-! Mathematical criterion used by the sorted Python sweep. The maximum
is over positive windows starting strictly before the right endpoint.
Windows starting there are tested separately. -/
namespace HasseCounting.Stack.Replay.Batch.Issued

def furthest (b : ℕ) : Ranges → ℕ
  | [] => 0
  | (x,y) :: xs => if x < y ∧ x < b then max y (furthest b xs) else furthest b xs

variable {xs : Ranges} {a b stop prior : ℕ}

theorem furthest_le :
    furthest b xs ≤ a ↔ ∀ r ∈ xs, r.1 < r.2 → r.1 < b → r.2 ≤ a := by
  induction xs with
  | nil => simp [furthest]
  | cons r xs ih =>
    obtain ⟨x,y⟩ := r
    rw [furthest]
    split
    · rename_i h
      simp only [max_le_iff,ih,List.forall_mem_cons,h.1,h.2,true_implies]
    · rename_i h
      rw [ih,List.forall_mem_cons]
      exact ⟨fun tail => ⟨fun pos lt => (h ⟨pos,lt⟩).elim,tail⟩,And.right⟩

theorem frontier_iff (ok : count stop xs = some prior) :
    (a,b) ∈ gaps stop xs ↔
      a < b ∧ b ≤ stop ∧ furthest b xs = a ∧
      (b = stop ∨ ∃ r ∈ xs, r.1 = b ∧ b < r.2) := by
  rw [gap_iff ok]
  constructor
  · rintro ⟨pos,bound,left,right,clear⟩
    have upper : furthest b xs ≤ a := by
      apply furthest_le.mpr
      intro r mem nonempty lt
      by_contra bad
      exact clear (max a r.1) (le_max_left _ _) (by omega)
        ⟨r,mem,le_max_right _ _,by omega⟩
    refine ⟨pos,bound,Nat.le_antisymm upper ?_,?_⟩
    · rcases left with zero | ⟨r,mem,l,u⟩
      · omega
      have reach := furthest_le.mp (le_refl (furthest b xs)) r mem (by omega) (by omega)
      omega
    · rcases right with eq | ⟨r,mem,l,u⟩
      · exact .inl eq
      refine .inr ⟨r,mem,?_,u⟩
      by_contra ne
      have := furthest_le.mp upper r mem (by omega) (by omega)
      omega
  · rintro ⟨pos,bound,eq,right⟩
    have upper := furthest_le.mp eq.le
    refine ⟨pos,bound,?_,?_,?_⟩
    · by_cases zero : a = 0
      · exact .inl zero
      right
      by_contra miss
      have low : furthest b xs ≤ a-1 := by
        apply furthest_le.mpr
        intro r mem nonempty lt
        have := upper r mem nonempty lt
        by_contra bad
        exact miss ⟨r,mem,by omega,by omega⟩
      omega
    · rcases right with last | ⟨r,mem,l,u⟩
      · exact .inl last
      · exact .inr ⟨r,mem,l.le,u⟩
    · rintro i lo hi ⟨r,mem,l,u⟩
      have := upper r mem (by omega) (by omega)
      omega

end HasseCounting.Stack.Replay.Batch.Issued
