import MathProofs.HasseJump.ExpressionExteriorIds
import MathProofs.HasseJump.ExpressionSaturateMinimum

/-! # One address per colour, one future bit per ordered colour pair

Zero forbids a colour. Positive digits give one plus a row number.
Allow an authorized colour to be unused, so a replacement can drop colours.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax Coded
open Cuts.Numeric (code inside)
open Profiles (target)

abbrev Slot := List ℕ × Row

def support (n : ℕ) (w : Tape) :=
  (List.range n).filter fun i => !decide (colour (Coded.read w).1 i = 0)

def points (d : Bool) (p : Poset) (a : Slot) (w : Tape) (i : ℕ) :=
  decide (shade a.2 (colour (Coded.read w).1 i - 1) = index d p a.1 i + 1)

def accepts (d : Bool) (p : Poset) (a : Slot) (w : Tape) :=
  decide (w.length ≤ horizon p.code.N) &&
    (eqN (support p.code.N w) a.1 && (a.1.all (points d p a w) &&
      matchesGraph d p.code a.2 w))

variable {d : Bool} {p : Poset} {k : ℕ} {t : Term (Fin p.code.N) (Fin k)}

theorem support_eq {n : ℕ} {u : Term (Fin n) (Fin k)} (ok : u.Valid) :
    support n (named u) = code u.verts := by
  rw [support,← List.map_coe_finRange_eq_range,List.filter_map,code,Frontier.Exact.row,
    Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => ?_)
  by_cases hx : x ∈ u.verts <;> simp [Function.comp_def,(read_spec ok).1,stamp,hx]

def Assigned (d : Bool) (p : Poset) (a : Row) (t : Term (Fin p.code.N) (Fin k)) :=
  ∀ x ∈ t.verts, shade a (t.color x).val = index d p (code t.verts) x.val + 1

theorem accepts_iff (a : Slot) :
    accepts d p a (named t) = true ↔ t.nodes ≤ horizon p.code.N ∧
      code t.verts = a.1 ∧ Assigned d p a.2 t ∧
      Fits d (target d p) (decode k k a.2).2 t := by
  have len : (named t).length = t.nodes := encode_length Fin.val Fin.val t
  have test : matchesGraph d p.code a.2 (named t) = true ↔
      Fits d (target d p) (decode k k a.2).2 t :=
    matchesGraph_iff (Saturated.reflects d p) _
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    len,eqN_iff,test,List.all_eq_true]
  have digit (ok : t.Valid) (eq : code t.verts = a.1) (x : Fin p.code.N) (hx : x ∈ t.verts) :
      points d p a (named t) x.val = true ↔
        shade a.2 (t.color x).val = index d p (code t.verts) x.val + 1 := by
    simp only [points,(read_spec ok).1,stamp,if_pos hx,Option.map_some,Option.getD_some,
      Nat.add_sub_cancel,decide_eq_true_eq,eq]
  constructor
  · rintro ⟨l,e,z,h⟩
    rw [support_eq h.valid] at e
    refine ⟨l,e,fun x hx => (digit h.valid e x hx).mp (z _ ?_),h⟩
    rw [← e]
    exact (inside _ _).mpr hx
  · rintro ⟨l,e,z,h⟩
    refine ⟨l,(support_eq h.valid).trans e,?_,h⟩
    intro i hi
    rw [← e,code] at hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    rw [← List.mem_toFinset,Frontier.Exact.row_set] at hx
    exact (digit h.valid e x hx).mpr (z x hx)

end HasseJump.Clique.Search.Exterior
