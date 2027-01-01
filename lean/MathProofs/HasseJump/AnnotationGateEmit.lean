import MathProofs.HasseJump.AnnotationGateSpec
import MathProofs.HasseJump.AnnotationPushCost

/-! # Charging the emission of literal, copy and product lines -/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open HasseTreedepth Param
open Binary (Word)
open Slots.Syntax (OpCode)

variable {M : CostModel} {X : Type} [Code X] {g : X → List Key}

theorem pts_copies {t : X → Cube} {i j : X → ℕ} (hg : PTS M g) (ht : PTS M t)
    (hi : PTS M i) (hj : PTS M j) :
    PTS M fun x => copies (g x) (t x) (i x) (j x) := by
  have u : PTS M fun z : X × Key => z.2 := PTS.snd
  have dest := (pts_triple (pts_up ht) (pts_up hi) (pts_up hj) u.fst').pair u.snd'
  exact PTS.map₂ (F := fun x a =>
    ((transform (t x) (i x) (j x) a,(a,a),[],[]) : Line)) hg
    (dest.pair ((u.pair u).pair (PTS.const (([],[]) : Word × Word))))

theorem pts_products {b : X → Book} {cs : X → List ℕ} (hb : PTS M b)
    (hc : PTS M cs) (hg : PTS M g) :
    PTS M fun x => products (b x) (cs x) (g x) := by
  have z : PTS M fun q : X × (Key × Key) × ℕ × ℕ => q.2 := PTS.snd
  have panels := hb.fst'.fst'.snd'
  have pairs := PTS.product' (PTS.product' hg hg) (PTS.product' panels panels)
  have left := pts_bits (pts_up hb) (pts_up hc) z.snd'.fst'
  have right := pts_bits (pts_up hb) (pts_up hc) z.snd'.snd'
  exact PTS.map₂ (F := fun x a =>
    (mergeKey (b x) a,a.1,bits (b x) (cs x) a.2.1,bits (b x) (cs x) a.2.2))
    pairs ((pts_mergeKey hb).pair (z.fst'.pair (left.pair right)))

private theorem pts_atoms {b : X → Book} {i : X → ℕ} (hb : PTS M b) (hi : PTS M i) :
    PTS M fun x => (Finset.univ : Finset (Bool × Bool)).toList.map fun z =>
      atomLine (flag (b x) (i x) z,z.2.toNat) (Counter.leafBits z) := by
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  have z : PTS M fun q : X × Bool × Bool => q.2 := PTS.snd
  have a := z.fst'.comp num
  have c := z.snd'.comp num
  have dest := (pts_triple (pts_up hb.snd'.fst'.fst') (pts_up hi) a c).pair c
  have w := PTS.cons' z.fst' (PTS.cons' z.snd' (PTS.const []))
  exact PTS.map₂ (F := fun x q =>
    atomLine (flag (b x) (i x) q,q.2.toNat) (Counter.leafBits q))
    (PTS.const (Finset.univ : Finset (Bool × Bool)).toList)
    (dest.pair ((PTS.const blankKeys).pair (w.pair (PTS.const []))))

theorem pts_emit : PTS M fun q : Context × OpCode => emit q.1 q.2 := by
  have e : PTS M fun q : Context × OpCode => q.1 := PTS.fst
  have a : PTS M fun q : Context × OpCode => q.2 := PTS.snd
  have b := e.fst'
  have g := e.comp pts_keys
  have i := PTS.getD' (PTS.range' e.snd'.fst') a.snd'.fst' 0
  have j := PTS.getD' (PTS.range' e.snd'.fst') a.snd'.snd' 0
  have tag (m : ℕ) := PTS.eq' a.fst' (PTS.const m)
  have fork := pts_products b e.snd'.snd'.fst' g
  have paint := pts_copies g b.snd'.snd'.fst'.fst' i j
  have link := pts_copies g b.snd'.snd'.fst'.snd' i j
  dsimp only [emit]
  refine a.fst'.pair (PTS.cond' (tag 0) ?_ (PTS.cond' (tag 1) (pts_atoms b i)
    (PTS.cond' (tag 2) fork (PTS.cond' (tag 3) paint link))))
  exact PTS.map₂ (F := fun x : Context × OpCode => fun _ : Unit =>
    atomLine (x.1.1.1.2.1,0) []) (PTS.const (Finset.univ : Finset Unit).toList)
    (((pts_up b.fst'.snd'.fst').pair (PTS.const 0)).pair
      (PTS.const (blankKeys,([] : Word),([] : Word))))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
