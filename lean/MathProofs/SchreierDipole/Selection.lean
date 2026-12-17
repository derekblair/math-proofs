import MathProofs.SchreierDipole.Trials
import MathProofs.SchreierDipole.FromPlane

namespace SchreierDipole.One

universe u

structure Failure where
  {F : Type u}
  [grp : AddCommGroup F]
  p : Plane F
  g : Board.{u}
  f : Projection p g
  no : ¬Dyadic (edge p)

def Out (g : Board) (t : List Triple) : Prop := ∀ r ∈ t, r.vanish g → False

variable {g : Board} {r : Triple} {t : List Triple}

theorem Out.nil : Out g [] := by simp [Out]
theorem Out.add (a : r.vanish g → False) (s : Out g t) : Out g (r::t) :=
  List.forall_mem_cons.mpr ⟨a,s⟩

theorem contest (a : Trial.{u} t) (b : Failure.{u}) (h : Out b.g t) : False := by
  let _ := b.grp
  obtain ⟨s,m,e⟩ := a b.F b.p b.g b.f b.no
  exact h s m e

theorem win (h : ∀ _ : Failure.{u}, False) : Solved.{u} := by
  intro F _ _ p
  obtain ⟨g,⟨f⟩⟩ := coordinates p
  by_contra no
  exact h ⟨p,g,f,no⟩

end SchreierDipole.One
