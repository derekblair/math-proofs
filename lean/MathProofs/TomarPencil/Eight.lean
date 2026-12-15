import MathProofs.TomarPencil.Charge

/-! Every sieved board has one of eight deficit types, before any enumeration
of grid placements or choices of bit order for a chart. -/
namespace TomarPencil
open Finset Columns Patterns
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}

namespace Board.Sieved

theorem reject (h : B.Sieved) {p : Patterns.Order} (hp : p ∈ orders)
    {U V W} (parts : B.parts = {U,V,W}) {T : Test} (ht : T ∈ tests)
    (codes : T.codes ∈ shuffles (B.signature p U) (B.signature p V) (B.signature p W)) :
    False := by
  have make (X Y Z) (e : B.parts = {X,Y,Z})
      (k : T.codes = (B.signature p X,B.signature p Y,B.signature p Z)) : False :=
    Frame.exclude ⟨h,p.1,p.2.1,p.2.2,hp,X,Y,Z,e,k⟩ ht
  simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at codes
  rcases codes with k|k|k|k|k|k
  all_goals apply make _ _ _ _ k
  all_goals first | exact parts | (ext z; rw [parts]; simp only [mem_insert,mem_singleton]; tauto)

theorem eight (h : B.Sieved) : ∃ t ∈ survivors, B.HasType t := by
  obtain ⟨t,ht,hm⟩ := h.pattern
  obtain ⟨p,hp,hp'⟩ := Columns.split _ ht (h.separated_parts hm)
  obtain ⟨X,Y,Z,e,rfl⟩ := hm
  have x := h.signature_eq (U := X) (by simp [e]) hp
  have y := h.signature_eq (U := Y) (by simp [e]) hp
  have z := h.signature_eq (U := Z) (by simp [e]) hp
  rcases hp' with a|⟨T,hT,k⟩
  · refine ⟨_,a,p,hp,X,Y,Z,e,?_⟩
    rw [x,y,z]
    rfl
  exact (h.reject hp e hT (by rw [x,y,z]; exact k)).elim

end Board.Sieved

def EightCensus (P L : Type*) [DecidableEq P] [DecidableEq L] (tables : List Entry) : Prop :=
  ∀ t ∈ survivors, ∀ B : Board P L, B.Sieved → B.HasType t →
    ∃ e ∈ tables, ∃ key choose dirs, B.Listed key choose e.choices dirs

theorem grids_of_eight {tables : List Entry} (h : EightCensus P L tables) :
    GridCensus P L tables := by
  intro _ _ B hb _
  obtain ⟨t,ht,k⟩ := hb.eight
  exact h t ht B hb k

end TomarPencil
