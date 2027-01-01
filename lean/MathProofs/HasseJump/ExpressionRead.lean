import MathProofs.HasseJump.ExpressionClean
import MathProofs.HasseJump.DagArcs
import MathProofs.HasseJump.DagMoveCost
import MathProofs.HasseJump.LinearPins

/-! # Reading a partial colouring and the edges on its support

The same scan supplies the final stack and the list of directed arcs.
In undirected mode we also read the list with the endpoints exchanged.
The on-support hypotheses matter for links with an absent endpoint.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax
open HasseJump.Clique.Slots.Syntax.Orientation (Frame Displays)
open Shortcut (record present atVertex edge)

def read (w : Tape) : Frame × Tape :=
  let s := (Compiler.annotate w).2.foldl (Orientation.writeBlock record ()) ([],[])
  (s.1.getD 0 [],s.2)

def colour (us : Frame) (x : ℕ) :=
  bif present us x then atVertex us x + 1 else 0

def both (d a b : Bool) := a || (!d && b)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)} {us : Frame}

private theorem colour_eq (h : Displays Fin.val t us) (x : Fin n) :
    colour us x.val = ((stamp t x).map fun i => i.val+1).getD 0 := by
  have hit : present us x.val = true ↔ x ∈ t.verts := by
    rw [present,List.any_eq_true]
    constructor
    · rintro ⟨a,ha,eq⟩
      obtain ⟨y,hy,rfl⟩ := h.origin a ha
      exact (show y = x from Fin.ext (of_decide_eq_true eq)) ▸ hy
    · exact fun hx => ⟨_,h.has x hx,decide_eq_true rfl⟩
  by_cases hx : x ∈ t.verts
  · have m : (x.val,(t.color x).val) ∈ us.filter (fun a => decide (a.1 = x.val)) :=
      List.mem_filter.mpr ⟨h.has x hx,decide_eq_true rfl⟩
    have headMem {l : Frame} {v : ℕ × ℕ} (p : v ∈ l) : l.getD 0 (0,0) ∈ l := by
      cases l with
      | nil => simp at p
      | cons a l => exact List.mem_cons_self
    have pick := headMem m
    obtain ⟨mem,e⟩ := List.mem_filter.mp pick
    obtain ⟨y,_,eq⟩ := h.origin _ mem
    have same : y = x := Fin.ext ((congrArg Prod.fst eq).trans (of_decide_eq_true e))
    subst y
    have c : atVertex us x.val = (t.color x).val := congrArg Prod.snd eq.symm
    rw [colour,hit.mpr hx,Bool.cond_true,c,stamp,if_pos hx] <;> rfl
  · rw [colour,Bool.eq_false_iff.mpr (mt hit.mp hx),Bool.cond_false,stamp,if_neg hx] <;> rfl

theorem read_spec (ok : t.Valid) :
    let s := read (named t)
    (∀ x : Fin n, colour s.1 x.val = ((stamp t x).map fun i => i.val+1).getD 0) ∧
    ∀ (d : Bool) (x : Fin n), x ∈ t.verts → ∀ y : Fin n, y ∈ t.verts →
      (both d (edge s.2 x.val y.val) (edge s.2 y.val x.val) = true ↔ t.edge d x y) := by
  obtain ⟨vs,ys,h,eq,arcs⟩ := Shortcut.scan_arcs ok false [] []
  simp only [read,Orientation.annotate_named ok,eq,List.nil_append]
  refine ⟨colour_eq h,?_⟩
  intro d x hx y hy
  cases d with
  | true => simp [both,arcs,hx,hy]
  | false => simp [both,arcs,hx,hy,symmetric_read]

variable {M : CostModel}

theorem pts_read : PTS M read := by
  have s := (((PTS.const ()).pair (Compiler.pts_annotate (M := M)).snd').comp
    (Orientation.pts_blocks record Shortcut.pts_record))
  exact (PTS.getD' s.fst' (PTS.const 0) []).pair s.snd'

theorem pts_colour : PTS M fun q : Frame × ℕ => colour q.1 q.2 := by
  have hit : PTS M fun q : Frame × ℕ => present q.1 q.2 :=
    pts_anyB (F := fun z : (Frame × ℕ) × ℕ × ℕ => decide (z.2.1 = z.1.2))
      PTS.fst (PTS.eq' PTS.snd.fst' PTS.fst.snd')
  exact PTS.cond' hit ((Shortcut.pts_atVertex PTS.fst PTS.snd).add (PTS.const 1)) (PTS.const 0)

end HasseJump.Clique.Search.Coded
