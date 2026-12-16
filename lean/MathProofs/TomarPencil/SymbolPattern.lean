import MathProofs.TomarPencil.OrbitBounds

/-! A matching forces one of two frequency patterns on all six
off-diagonal squares. The classification uses no enumeration. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

def Uniform : Prop :=
  (∀ x ∈ U \ Q.I, T.freq Q.rows x = 0 ∨ T.freq Q.rows x = 3) ∧
  ∀ y ∈ S.extra, T.freq Q.rows y = 1

def Mixed : Prop :=
  (∀ x ∈ U \ Q.I, T.freq Q.rows x = 1 ∨ T.freq Q.rows x = 2) ∧
  ((U \ Q.I).filter fun x => T.freq Q.rows x = 1).card = 3 ∧
  Q.doubles.card = 3

theorem uniform_of_simple (h : ∀ R : S.Selection U D o, R.Matching)
    (e : ∀ y ∈ S.extra, T.freq Q.rows y = 1) : Q.Uniform ∧ Q.rev.Uniform := by
  have f (y) (i : y ∈ S.extra) : T.freq Q.rev.rows y = 1 := by
    have := Q.extra_freq i
    have := e _ i
    omega
  have no (R : S.Selection U D o) (s : ∀ y ∈ S.extra, T.freq R.rows y = 1)
      (x) (a : x ∈ U \ R.I) : T.freq R.rows x ≠ 1 := by
    intro one
    have eq : R.doubles = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y i
      obtain ⟨j,t⟩ := mem_filter.mp i
      rw [s _ j] at t
      contradiction
    have g := R.doubles_card h a one
    rw [eq,card_empty] at g
    contradiction
  have b (x) (a : x ∈ U \ Q.I) := no Q e x a
  have c (x) (a : x ∈ U \ Q.I) := no Q.rev f x a
  refine ⟨⟨?_,e⟩,⟨?_,f⟩⟩ <;> intro x i <;>
    have g := Q.common_freq i <;> have j := b x i <;> have k := c x i <;> omega

theorem simple_of_zero (a : x ∈ U \ Q.I) (zero : T.freq Q.rows x = 0) :
    ∀ y ∈ S.extra, T.freq Q.rows y = 1 := by
  intro z k
  refine saturated ?_ (Q.extra_sum.trans (T.nine _ S.column).symm) k
  intro y i
  have g := Q.extra_freq i
  by_contra n
  obtain ⟨l,k,b,_⟩ := Q.double_hits a i (by omega)
  have pos : 0 < T.freq Q.orbit x := card_pos.mpr ⟨l,mem_filter.mpr ⟨k,b⟩⟩
  rw [Q.orbit_freq (.inl (mem_sdiff.mp a).1),zero] at pos
  contradiction

theorem mixed_of_positive (h : ∀ R : S.Selection U D o, R.Matching)
    (p : ∀ x ∈ U \ Q.I, T.freq Q.rows x ≠ 0)
    (q : ∀ x ∈ U \ Q.I, T.freq Q.rev.rows x ≠ 0) : Q.Mixed := by
  have m (x) (i : x ∈ U \ Q.I) : T.freq Q.rows x = 1 ∨ T.freq Q.rows x = 2 := by
    have := p _ i
    have := q _ i
    have := Q.common_freq i
    omega
  have num : ((U \ Q.I).filter fun x => T.freq Q.rows x = 1).card = 3 := by
    have t (x) (i : x ∈ U \ Q.I) : T.freq Q.rows x + (if T.freq Q.rows x = 1 then 1 else 0) = 2 := by
      have := m _ i
      split <;> omega
    have eq := sum_congr rfl t
    rw [sum_add_distrib,Q.common_sum,← card_filter,sum_const,Q.common_size] at eq
    simp only [smul_eq_mul] at eq
    omega
  obtain ⟨x,i⟩ := card_pos.mp (Nat.lt_of_lt_of_eq (by decide : 0 < 3) num.symm)
  exact ⟨m,num,Q.doubles_card h (mem_filter.mp i).1 (mem_filter.mp i).2⟩

theorem patterns (h : ∀ R : S.Selection U D o, R.Matching) :
    (Q.Uniform ∧ Q.rev.Uniform) ∨ (Q.Mixed ∧ Q.rev.Mixed) := by
  by_cases p : ∃ x ∈ U \ Q.I, T.freq Q.rows x = 0
  · obtain ⟨x,i,j⟩ := p
    exact .inl (Q.uniform_of_simple h (Q.simple_of_zero i j))
  by_cases q : ∃ x ∈ U \ Q.I, T.freq Q.rev.rows x = 0
  · obtain ⟨x,i,j⟩ := q
    exact .inl (Q.rev.uniform_of_simple h (Q.rev.simple_of_zero i j)).symm
  push Not at p q
  exact .inr ⟨Q.mixed_of_positive h p q,Q.rev.mixed_of_positive h q p⟩

end TomarPencil.TD.Skeleton.Selection
