import MathProofs.HasseJump.AnnotationDenseLookup
import MathProofs.HasseJump.StackStep

/-! # Costs of the five postorder instructions

The area and both panel words are generated from the supplied list,
including repeated colours. All the estimates here hold on arbitrary
stacks, including those reached by malformed tapes.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
open Slots.Syntax (OpCode)
open Frontier.Transfer.Traversal (pts_tail)
open Binary (Word)
attribute [local instance] rawFintype

variable {k : ℕ} {M : CostModel} {X : Type} [Code X]

theorem pts_grid {n : X → ℕ} (hn : PTS M n) :
    PTS M fun x => grid (Fin k) (n x) :=
  PTS.product' (PTS.const (Finset.univ : Finset (Report (Fin k))).toList)
    (PTS.range' (hn.add (PTS.const 1)))

theorem pts_cells : PTS M fun q : List (Fin k) × Panel (Fin k) => cells q.1 q.2 := by
  have read : PTS M fun q : Panel (Fin k) × Fin k × Fin k => q.1 q.2.1 q.2.2 :=
    (lookup_panel.prod (lookup_colour.prod lookup_colour)).apply _ false
  exact PTS.map₂ (F := fun (q : List (Fin k) × Panel (Fin k)) (ij : Fin k × Fin k) =>
      q.2 ij.1 ij.2) (PTS.product' PTS.fst PTS.fst)
    ((PTS.fst.snd'.pair PTS.snd).comp read)

theorem pts_area {ks : X → List (Fin k)} (cs : PTS M ks) :
    PTS M fun x => area (ks x) :=
  (PTS.length' cs).mul (PTS.length' cs)

theorem pts_panels {ks : X → List (Fin k)} {w : X → Word} {o d : X → ℕ}
    (cs : PTS M ks) (hw : PTS M w) (ho : PTS M o) (hd : PTS M d) :
    PTS M fun x => panels (ks x) (w x) (o x) (d x) := by
  have bits : PTS M fun q : X × Panel (Fin k) => cells (ks q.1) q.2 :=
    ((pts_up cs).pair PTS.snd).comp pts_cells
  have side {i : X → ℕ} (h : PTS M i) :
      PTS M fun x => literals (w x) (i x) (cells (ks x)) id :=
    pts_literals (bits := fun x => cells (ks x)) (key := fun _ => id) hw h bits PTS.snd
  exact pts_cross hd (side ho) (side (ho.add (pts_area cs)))

theorem pts_fork {ks : X → List (Fin k)} {w : X → Word} {o d : X → ℕ}
    {l r : X → Frame k} (cs : PTS M ks) (hw : PTS M w) (ho : PTS M o) (hd : PTS M d)
    (hl : PTS M l) (hr : PTS M r) :
    PTS M fun x => fork (ks x) (w x) (o x) (d x) (l x) (r x) :=
  pts_send (g := fun _ => joinRows) (pts_cross hd (pts_cross hd hl hr)
    (pts_panels cs hw ho hd)) (PTS.snd.comp pts_joinRows)

abbrev Request (k : ℕ) := Env k × Stack k × OpCode

variable [NeZero k]

theorem pts_candidates : PTS M fun q : Request k => candidates q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : Request k => q := PTS.ident
  have e := q.fst'
  have a := q.snd'.snd'
  have o := q.snd'.fst'.fst'
  have fs := q.snd'.fst'.snd'
  have w := e.snd'.snd'.snd'
  have i : PTS M fun q : Request k => colour k q.2.2.2.1 :=
    PTS.getD' (PTS.const (List.finRange k)) a.snd'.fst' 0
  have j : PTS M fun q : Request k => colour k q.2.2.2.2 :=
    PTS.getD' (PTS.const (List.finRange k)) a.snd'.snd' 0
  have r := PTS.getD' fs (PTS.const 0) []
  have l := PTS.getD' fs (PTS.const 1) []
  have tag (m : ℕ) := PTS.eq' a.fst' (PTS.const m)
  dsimp only [candidates]
  refine PTS.cond' (tag 0) ?_ (PTS.cond' (tag 1) ?_ (PTS.cond' (tag 2)
    (pts_fork e.fst' w o e.snd'.snd'.fst' l r) (PTS.cond' (tag 3) ?_ ?_)))
  · exact pts_literals (bits := fun _ (_ : Unit) => []) (key := fun _ _ => (blank (Fin k),0))
      w o (PTS.const []) (PTS.const _)
  · exact pts_literals (bits := fun _ => Counter.leafBits)
      (key := fun x : Request k => leaf (colour k x.2.2.2.1)) w o
      (PTS.snd.comp ((lookup_bool.prod lookup_bool).apply Counter.leafBits []))
      (((pts_up i).pair PTS.snd).comp pts_atom)
  · exact pts_send (g := fun x : Request k => advance
        (Term.recode (colour k x.2.2.2.1) (colour k x.2.2.2.2)) (fun _ _ => false)) r
      (((pts_up (i.pair j)).pair PTS.snd).comp
        (pts_advance Term.recode (fun _ _ _ _ => false)))
  · exact pts_send (g := fun x : Request k => advance id (fun u v =>
        decide (u = colour k x.2.2.2.1 ∧ v = colour k x.2.2.2.2))) r
      (((pts_up (i.pair j)).pair PTS.snd).comp
        (pts_advance (fun _ _ => id) (fun a b u v => decide (u = a ∧ v = b))))

theorem pts_tick : PTS M fun q : Request k => tick q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : Request k => q := PTS.ident
  have tag := q.snd'.snd'.fst'
  have m := pts_area q.fst'.fst'
  have s := q.snd'.fst'
  have deltaCost := PTS.cond' (PTS.eq' tag (PTS.const 1)) (PTS.const 2)
    (PTS.cond' (PTS.eq' tag (PTS.const 2)) (m.add m) (PTS.const 0))
  have tail := pts_tail s.snd' []
  have restCost := PTS.cond' (PTS.le' tag (PTS.const 1)) s.snd'
    (PTS.cond' (PTS.eq' tag (PTS.const 2)) (pts_tail tail []) tail)
  have frame := pts_pack q.fst'.snd'.snd'.fst' (pts_grid (k := k) q.fst'.snd'.fst')
    pts_candidates lookup_row
  exact (s.fst'.add deltaCost).pair (PTS.cons' frame restCost)

end HasseJump.Clique.Verifier.Sparse.Dense
