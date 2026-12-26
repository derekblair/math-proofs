import MathProofs.ATSPCore.MatchState

/-! The fixed schedule gives the same signed optimum as the unpadded
assignment algorithm, including infeasibility on a missing-edge table. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Hungarian Circuit
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] [Emit.Enum V] {w : Table V} {R U : Finset V} {b : ℕ}

theorem process_spec (price : Priced R U w (2^b)) (l : List V) (nd : l.Nodup) :
    Completed w R U (l.toFinset ∩ R) (process w R U b l) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil,empty_inter]
    right
    refine ⟨id,rfl,empty_subset _,?_,?_⟩
    · intro x hx y hy _
      simpa [plan,process,boot] using (abs_le.mp (price x hx y hy)).1
    exact ⟨⟨by simp,by simp,by simp [plan,process,boot]⟩,by simp,by simp⟩
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp nd
    let s := process w R U b l
    rw [List.toFinset_cons]
    change Completed _ _ _ _ (block w R U v s)
    rcases ih hl with a|⟨no,eq,h⟩
    · have act : s.active := a.1
      rw [block,ite_eq_right (by tauto)]
      exact .inl a
    change ¬s.active at no
    by_cases mem : v ∈ R
    · have e : insert v l.toFinset ∩ R = insert v (l.toFinset ∩ R) := by
        ext x
        by_cases he : x = v <;> simp [he,mem]
      have ne : v ∉ l.toFinset ∩ R := fun q => hv (List.mem_toFinset.mp (mem_inter.mp q).1)
      rw [e,block,ite_eq_left ⟨mem,no⟩]
      apply finish (s := beginRow v s) (D := insert v (l.toFinset ∩ R)) (by convert seed_inv h ne using 2 <;> first | rfl | exact congrArg _ (Subsingleton.elim _ _))
        (insert_subset mem inter_subset_right) h.sub trivial
        (congrArg (insert v) eq)
      exact (Nat.lt_succ_of_le (card_le_univ _)).trans_le (Nat.le_add_left ..)
    have e : insert v l.toFinset ∩ R = l.toFinset ∩ R := by
      ext x
      by_cases he : x = v <;> simp [he,mem]
    rw [e,block,ite_eq_right (by tauto)]
    exact .inr ⟨no,eq,h⟩

def reduce (w : Table V) (R : Finset V) (s : State V) :=
  if s.active then none else some (∑ x ∈ R, cost w x (s.f x))

theorem reduce_correct (price : Priced R U w (2^b)) (sq : R.card = U.card) :
    reduce w R (finalState w R U b) = Hungarian.solve R U w := by
  have g := process_spec price (Emit.Enum.items V) Emit.Enum.nodup
  rw [show (Emit.Enum.items V).toFinset = univ from
    eq_univ_of_forall fun v => List.mem_toFinset.mpr (Emit.Enum.full v),univ_inter] at g
  apply Stream.ext_cost
  intro z
  rw [Hungarian.correct sq,finalState,reduce]
  rcases g with ⟨act,no⟩|⟨off,_,ok⟩
  · rw [ite_eq_left act]
    refine iff_of_false (by simp [Word.Le]) ?_
    rintro ⟨f,d,h,e,_⟩
    exact no ⟨f,h,fun x hx => by simp [e x hx]⟩
  rw [ite_eq_right off,optimum ok sq]
  simp [Word.Le,plan]

end ATSPCore.Chip
