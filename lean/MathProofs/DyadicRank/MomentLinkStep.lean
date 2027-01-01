import MathProofs.DyadicRank.MomentLinkPotential

/-! One occurrence of a raw arc. A tie between different
names goes to the target name. Repetitions test the same pair
of tags and can do no further relabelling. -/
namespace DyadicRank.MomentLink
variable {n : ℕ} {t : Book n} {x y : Fin n}

def step (t : Book n) (x y : Fin n) : Book n × ℕ :=
  let i := t.tag x
  let j := t.tag y
  if i = j then (t,0)
  else if t.size i ≤ t.size j then splice t i j
  else splice t j i

def Agrees (t : Book n) (f : Fin n → Bool) := ∀ a, f (t.tag a) = f a

structure Joined (t : Book n) (x y : Fin n) (v : Book n × ℕ) : Prop where
  good : Good v.1
  paid : potential t + v.2 ≤ potential v.1
  join : v.1.tag x = v.1.tag y
  keep : ∀ a b, t.tag a = t.tag b → v.1.tag a = v.1.tag b
  agree : ∀ f, Agrees t f → f x = f y → Agrees v.1 f

theorem splice_joined (ht : Good t) (h : t.tag x ≠ t.tag y)
    (hs : t.size (t.tag x) ≤ t.size (t.tag y)) :
    Joined t x y (splice t (t.tag x) (t.tag y)) := by
  refine ⟨splice_good ht h,splice_paid ht hs,?_,?_,?_⟩
  · rw [splice_tag ht,splice_tag ht,ite_eq_left rfl,ite_eq_right (Ne.symm h)]
  · intro a b e
    rw [splice_tag ht,splice_tag ht,e]
  · intro f hf he a
    rw [splice_tag ht]
    by_cases ha : t.tag a = t.tag x
    · rw [ite_eq_left ha,hf y,← he,← hf x,← ha,hf a]
    · rw [ite_eq_right ha,hf a]

theorem step_joined (ht : Good t) (x y : Fin n) : Joined t x y (step t x y) := by
  by_cases h : t.tag x = t.tag y
  · simp only [step,ite_eq_left h]
    exact ⟨ht,le_rfl,h,fun _ _ he => he,fun _ hf _ => hf⟩
  · simp only [step,ite_eq_right h]
    split
    next hs => exact splice_joined ht h hs
    next hs =>
      have ha := splice_joined ht (Ne.symm h) (le_of_not_ge hs)
      exact ⟨ha.good,ha.paid,ha.join.symm,ha.keep,fun f hf he => ha.agree f hf he.symm⟩

end DyadicRank.MomentLink
