import MathProofs.HasseJump.AnnotationInterpreter

/-! # Polynomial access to variable transition data

All list indices, including report addresses, are charged at their
ordinary coded sizes. The polynomial works on arbitrary supplied data.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Param
open Binary (Word)
open CountProgram.Guarded (allows pts_allows)
open Circuit (guardBits)

variable {M : CostModel} {X : Type} [Code X] {b : X → Book} {cs : X → List ℕ}

theorem pts_triple {t : X → Cube} {i j a : X → ℕ} (ht : PTS M t) (hi : PTS M i)
    (hj : PTS M j) (ha : PTS M a) :
    PTS M fun x => triple (t x) (i x) (j x) (a x) :=
  PTS.getD' (PTS.getD' (PTS.getD' ht hi []) hj []) ha 0

theorem pts_square (h : PTS M cs) : PTS M fun x => square (cs x) :=
  (PTS.length' h).mul (PTS.length' h)

theorem pts_bits {p : X → ℕ} (hb : PTS M b) (hc : PTS M cs) (hp : PTS M p) :
    PTS M fun x => bits (b x) (cs x) (p x) := by
  have mat := PTS.getD' hb.snd'.fst'.snd' hp []
  exact PTS.map₂ (F := fun x (ij : ℕ × ℕ) => bit (b x) (p x) ij.1 ij.2)
    (PTS.product' hc hc) (PTS.getD' (PTS.getD' (pts_up mat) PTS.snd.fst' []) PTS.snd.snd' false)

variable {w : X → Word} {o d : X → ℕ}

theorem pts_choices (hb : PTS M b) (hc : PTS M cs) (hw : PTS M w) (ho : PTS M o) :
    PTS M fun x => choices (b x) (cs x) (w x) (o x) := by
  have panel : PTS M fun z : X × ℕ => bits (b z.1) (cs z.1) z.2 :=
    pts_bits (pts_up hb) (pts_up hc) PTS.snd
  have accept := ((pts_up hw).pair (pts_guardBits (pts_up ho) panel)).comp pts_allows
  exact PTS.map₂ (F := fun x p => (p,[allows (w x) (guardBits (o x) (bits (b x) (cs x) p))]))
    hb.fst'.fst'.snd' (PTS.snd.pair (PTS.cons' accept (PTS.const [])))

theorem pts_mergeKey (hb : PTS M b) :
    PTS M fun z : X × (Key × Key) × ℕ × ℕ => mergeKey (b z.1) z.2 := by
  have z : PTS M fun z : X × (Key × Key) × ℕ × ℕ => z.2 := PTS.snd
  have left := z.fst'.fst'
  have right := z.fst'.snd'
  have tab := PTS.getD' (pts_up hb.snd'.snd'.snd') left.fst' []
  exact (pts_triple tab right.fst' z.snd'.fst' z.snd'.snd').pair (left.snd'.add right.snd')

theorem pts_mergeSheets {u v : X → Sheet} (hb : PTS M b) (hc : PTS M cs)
    (hw : PTS M w) (ho : PTS M o) (hd : PTS M d) (hu : PTS M u) (hv : PTS M v) :
    PTS M fun x => mergeSheets (b x) (cs x) (w x) (o x) (d x) (u x) (v x) := by
  have panels := pts_cross hd (pts_choices hb hc hw ho)
    (pts_choices hb hc hw (ho.add (pts_square hc)))
  exact pts_send (g := fun x => mergeKey (b x)) (pts_cross hd (pts_cross hd hu hv) panels)
    (pts_mergeKey hb)

theorem pts_rewrite {t : X → Cube} {i j : X → ℕ} {r : X → Sheet}
    (ht : PTS M t) (hi : PTS M i) (hj : PTS M j) (hr : PTS M r) :
    PTS M fun x => send (r x) (transform (t x) (i x) (j x)) :=
  pts_send (g := fun x => transform (t x) (i x) (j x)) hr
    ((pts_triple (pts_up ht) (pts_up hi) (pts_up hj) PTS.snd.fst').pair PTS.snd.snd')

theorem pts_flags {i : X → ℕ} (hb : PTS M b) (hi : PTS M i) (hw : PTS M w)
    (ho : PTS M o) : PTS M fun x =>
      literals (w x) (o x) Counter.leafBits (fun z => (flag (b x) (i x) z,z.2.toNat)) := by
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  have a : PTS M fun z : X × Bool × Bool => z.2.1.toNat := PTS.snd.fst'.comp num
  have c : PTS M fun z : X × Bool × Bool => z.2.2.toNat := PTS.snd.snd'.comp num
  exact pts_literals (bits := fun _ => Counter.leafBits)
    (key := fun x z => (flag (b x) (i x) z,z.2.toNat)) hw ho
    (PTS.snd.comp ((lookup_bool.prod lookup_bool).apply Counter.leafBits []))
    ((pts_triple (pts_up hb.snd'.fst'.fst') (pts_up hi) a c).pair c)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
