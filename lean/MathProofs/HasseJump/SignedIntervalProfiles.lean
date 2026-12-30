import MathProofs.HasseJump.SignedIntervalOrder
import MathProofs.HasseJump.DagStable
import MathProofs.HasseJump.WeightedPresentation

/-! # Profiles for the generator of the thinned order

The first profile uses original reachability. Three global flags then
determine contacts of a generating relation across every cut. Its
transitive closure is the thinned order. The recoloured terms below
record cuts and colours only and make no assertion about their edges.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

variable {V K J : Type} [DecidableEq V]

def recolor (empty : K → J) (f : V → J) : Term V K → Term V J
  | .empty i => .empty (empty i)
  | .leaf v _ => .leaf v (f v)
  | .fork l r => .fork (recolor empty f l) (recolor empty f r)
  | .paint _ _ t => recolor empty f t
  | .link _ _ t => recolor empty f t

theorem recolor_verts (empty : K → J) (f : V → J) (t : Term V K) :
    (recolor empty f t).verts = t.verts := by
  induction t <;> simp only [recolor,Term.verts, *]

theorem recolor_at [DecidableEq J] (empty : K → J) (f : V → J) (t : Term V K)
    {a : V} (h : a ∈ t.verts) : (recolor empty f t).color a = f a := by
  induction t with
  | empty i => simp [Term.verts] at h
  | leaf v i =>
    rw [Term.verts,Finset.mem_singleton] at h
    subst a
    rfl
  | fork l r il ir =>
    rw [recolor,Term.color,recolor_verts]
    split
    · exact il (by assumption)
    · exact ir ((Finset.mem_union.mp h).resolve_left (by assumption))
  | paint i j t ih => exact ih h
  | link i j t ih => exact ih h

variable (x : Source)

def generator (a b : Fin x.1.code.N) :=
  x.1.code.rel a b ∧ lower x a.val = true ∧ upper x b.val = true ∧ (active x a ∨ active x b)

theorem generator_path (a b : Fin x.1.code.N) :
    (thin x).code.rel a b ↔ Relation.TransGen (generator x) a b := by
  constructor
  · intro h
    obtain ⟨⟨ab,lo⟩,hi,m⟩ := (keep_iff x a b).mp h
    rcases m with hit | ⟨z,az,l,r⟩
    · exact .single ⟨ab,lo,hi,hit⟩
    have left : generator x a z := ⟨l,lo,Bool.or_eq_true_iff.mpr (.inl az),.inr az⟩
    have right : generator x z b := ⟨r,Bool.or_eq_true_iff.mpr (.inl az),hi,.inl az⟩
    exact .tail (.single left) right
  · intro p
    induction p using Relation.TransGen.trans_induction_on with
    | single e => exact (keep_iff x _ _).mpr ⟨⟨e.1,e.2.1⟩,e.2.2.1,.inl e.2.2.2⟩
    | trans _ _ l r => exact (thin x).isPoset.trans _ _ _ l r

abbrev Mark (K : Type) := Dag.Profile K × Bool × Bool × Bool

def zeroMark (i : K) : Mark K := ((i,∅,∅),false,false,false)

variable [DecidableEq K] (t : Term (Fin x.1.code.N) K)

def marked := recolor zeroMark (fun a =>
  (Dag.profile x.1.code.rel t a,incident x a.val,lower x a.val,upper x a.val)) t

theorem marked_verts : (marked x t).verts = t.verts := recolor_verts _ _ _

theorem marked_color {a : Fin x.1.code.N} (ha : a ∈ t.verts) :
    (marked x t).color a =
      (Dag.profile x.1.code.rel t a,incident x a.val,lower x a.val,upper x a.val) :=
  recolor_at _ _ _ ha

theorem marked_twins (tw : t.Twins (Covers x.1.code.rel)) :
    (marked x t).Twins (generator x) := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  intro a ha b hb eq z hz
  rw [marked_verts] at ha hb hz
  rw [marked_color x t ha,marked_color x t hb] at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨e,inc,lo,hi⟩ := eq
  have edges := (Dag.outside (Verifier.Weighted.cover_reach (lt := x.1.code.rel))
    tw ha hb e hz).1
  constructor <;> simp only [generator,active,inc,lo,hi,edges.1,edges.2] <;> exact Iff.rfl

end HasseJump.Clique.Active.Interval
