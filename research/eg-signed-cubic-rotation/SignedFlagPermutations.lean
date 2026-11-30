namespace EGRotation
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)

abbrev Flag := G.Dart × Bool

def edgeLabel (d : G.Dart) : G.edgeSet := ⟨d.edge,d.edge_mem⟩

theorem edgeLabel_reverse (d : G.Dart) : edgeLabel G d.symm=edgeLabel G d :=
  Subtype.ext d.edge_symm

def crossFn (tw : G.edgeSet→Bool) (x : Flag G) : Flag G :=
  (x.1.symm,!(x.2 ^^ tw (edgeLabel G x.1)))

theorem cross_involutive (tw : G.edgeSet→Bool) : Function.Involutive (crossFn G tw) := by
  rintro ⟨d,b⟩
  unfold crossFn
  simp only [edgeLabel_reverse, SimpleGraph.Dart.symm_symm]
  cases b <;> cases tw (edgeLabel G d) <;> rfl

def cross (tw : G.edgeSet→Bool) : Equiv.Perm (Flag G) :=
  ⟨crossFn G tw,crossFn G tw,cross_involutive G tw,cross_involutive G tw⟩

def cornerFn (R : Rotation G) (x : Flag G) : Flag G :=
  ((if x.2 then R.ports.symm x.1 else R.ports x.1),!x.2)

theorem corner_involutive (R : Rotation G) : Function.Involutive (cornerFn G R) := by
  rintro ⟨d,b⟩
  cases b <;> simp [cornerFn]

def corner (R : Rotation G) : Equiv.Perm (Flag G) :=
  ⟨cornerFn G R,cornerFn G R,corner_involutive G R,corner_involutive G R⟩

def signedAdvance (R : Rotation G) (tw : G.edgeSet→Bool) : Equiv.Perm (Flag G) :=
  (cross G tw).trans (corner G R)

theorem signed_reflection (R : Rotation G) (tw : G.edgeSet→Bool) (x : Flag G) :
    cross G tw (signedAdvance G R tw x) =
      (signedAdvance G R tw).symm (cross G tw x) := rfl

theorem noFlagFixedByCross (tw : G.edgeSet→Bool) (x : Flag G) : cross G tw x ≠ x := by
  intro h
  exact x.1.symm_ne (congrArg Prod.fst h)

theorem noFlagFixedByCorner (R : Rotation G) (x : Flag G) : corner G R x ≠ x := by
  rintro h
  have hb := congrArg Prod.snd h
  change (!x.2)=x.2 at hb
  cases x.2 <;> simp_all

theorem noFlagCrossEqualsAdvance (R : Rotation G) (tw : G.edgeSet→Bool) (x : Flag G) :
    cross G tw x ≠ signedAdvance G R tw x := by
  intro h
  exact noFlagFixedByCorner G R (cross G tw x) h.symm

#print axioms signed_reflection
#print axioms noFlagCrossEqualsAdvance
end EGRotation
