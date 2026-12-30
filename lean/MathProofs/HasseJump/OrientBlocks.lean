import MathProofs.HasseJump.OrientTests
import MathProofs.HasseJump.OrientTape
import MathProofs.HasseJump.SlotBankCost

/-! # Producing one directed block and maintaining the vertex lists -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
open Frontier.Transfer.Traversal (pts_tail)

variable {M : CostModel} {A : Type} [Code A]
  {K I J X : A → ℕ} {P : A → PosetCode} {U : A → Faces} {B : A → Bool}

private theorem pts_one {T : Type} [Code T] {F : A → T} (h : PTS M F) :
    PTS M fun a => [F a] := PTS.cons' h (PTS.const [])

theorem pts_recode (i : PTS M I) (j : PTS M J) (x : PTS M X) :
    PTS M fun a => Term.recode (I a) (J a) (X a) :=
  PTS.ite (c := fun a => X a = I a) (x.beq i) j x

theorem pts_shades (k : PTS M K) : PTS M fun a => shades (K a) :=
  PTS.product' (PTS.range' k) (PTS.const ([false,true] ×ˢ [false,true]))

theorem pts_recolour {L : A → List Label} (ks : PTS M L) (f : A → Label → Label)
    (hf : PTS M fun z : A × Label => f z.1 z.2) :
    PTS M fun a => recolour (L a) (f a) := by
  have i : PTS M fun z : A × Label => pack z.2 := pts_pack PTS.snd
  have j := pts_pack hf
  exact PTS.flatMap₂ (F := fun (a : A) (v : Label) =>
    bif decide (pack v = pack (f a v)) then [] else [(3,pack v,pack (f a v))])
    (Frontier.pts_reverse ks) (PTS.cond' (PTS.eq' i j) (PTS.const [])
      (pts_one ((PTS.const 3).pair (i.pair j))))

theorem pts_connect {L : A → List (Label × Label)} (l : PTS M L) :
    PTS M fun a => connect (L a) :=
  PTS.map₂ (F := fun (_ : A) (v : Label × Label) => (4,pack v.1,pack v.2)) (Frontier.pts_reverse l)
    ((PTS.const 4).pair ((pts_pack PTS.snd.fst').pair (pts_pack PTS.snd.snd')))

theorem pts_passes (p : PTS M P) (k : PTS M K) (b : PTS M B) (us : PTS M U) :
    PTS M fun a => passes (P a) (K a) (B a) (U a) := by
  have ks := pts_shades k
  have pairs := PTS.filter₂ (P := fun a => crosses (P a) (U a)) (PTS.product' ks ks)
    (pts_crosses (pts_up p) (pts_up us) PTS.snd)
  have lower := pts_recolour ks (fun a => lowerBit (live (P a) (U a)))
    (PTS.snd.fst'.pair (PTS.snd.snd'.fst'.pair
      (PTS.snd.snd'.snd'.and' (pts_live (pts_up p) (pts_up us) PTS.snd))))
  have shift := pts_recolour ks (fun a => move (B a))
    (PTS.snd.fst'.pair ((pts_up b).pair PTS.snd.snd'.snd'))
  exact PTS.append' (PTS.append' (pts_connect pairs) lower) shift

theorem pts_advance : PTS M fun q : Stack × Compiler.Node => advance q.1 q.2 := by
  have fs : PTS M fun q : Stack × Compiler.Node => q.1 := PTS.fst
  have o : PTS M fun q : Stack × Compiler.Node => q.2.2 := PTS.snd.snd'
  have i := o.snd'.fst'
  have j := o.snd'.snd'
  have right := PTS.getD' fs (PTS.const 0) []
  have rest := pts_tail fs []
  have union := PTS.append' (PTS.getD' fs (PTS.const 1) []) right
  have paint := PTS.map₂ (F := fun (q : Stack × Compiler.Node) (v : ℕ × ℕ) =>
      (v.1,Term.recode q.2.2.2.1 q.2.2.2.2 v.2)) right
    (PTS.snd.fst'.pair (pts_recode (pts_up i) (pts_up j) PTS.snd.snd'))
  have tag := fun m : ℕ => PTS.eq' o.fst' (PTS.const m)
  exact PTS.cond' (tag 0) (PTS.cons' (PTS.const []) fs)
    (PTS.cond' (tag 1) (PTS.cons' (pts_one (j.pair i)) fs)
      (PTS.cond' (tag 2) (PTS.cons' union (pts_tail rest []))
        (PTS.cond' (tag 3) (PTS.cons' paint rest) fs)))

theorem pts_emit : PTS M fun q : Env × Stack × Compiler.Node => emit q.1 q.2.1 q.2.2 := by
  have e : PTS M fun q : Env × Stack × Compiler.Node => q.1 := PTS.fst
  have fs : PTS M fun q : Env × Stack × Compiler.Node => q.2.1 := PTS.snd.fst'
  have a : PTS M fun q : Env × Stack × Compiler.Node => q.2.2 := PTS.snd.snd'
  have i := a.snd'.snd'.fst'
  have j := a.snd'.snd'.snd'
  have us := PTS.append'
    (pts_faces e.fst' (PTS.const false) (PTS.getD' fs (PTS.const 1) []))
    (pts_faces e.fst' (PTS.const true) (PTS.getD' fs (PTS.const 0) []))
  have zero := pts_pack (i.pair (a.fst'.pair (PTS.const false)))
  have bit := pts_outside e.fst' (pts_one (j.pair i)) j
  have leaf := pts_pack (i.pair (a.fst'.pair bit))
  have fork := PTS.cons' (PTS.const (2,0,0)) (pts_passes e.fst' e.snd' a.fst' us)
  have paint := pts_recolour (pts_shades e.snd')
    (fun q : Env × Stack × Compiler.Node => changeName q.2.2.2.2.1 q.2.2.2.2.2)
    ((pts_recode (pts_up i) (pts_up j) PTS.snd.fst').pair PTS.snd.snd')
  have tag := fun m : ℕ => PTS.eq' a.snd'.fst' (PTS.const m)
  exact PTS.cond' (tag 0) (pts_one ((PTS.const 0).pair (zero.pair (PTS.const 0))))
    (PTS.cond' (tag 1) (pts_one ((PTS.const 1).pair (leaf.pair j)))
      (PTS.cond' (tag 2) fork (PTS.cond' (tag 3) paint (PTS.const []))))

theorem pts_writeBlock {E : Type} [Code E] {block : E → Stack → Compiler.Node → Tape}
    (cost : PTS M fun q : E × Stack × Compiler.Node => block q.1 q.2.1 q.2.2) :
    PTS M fun q : E × (Stack × Tape) × Compiler.Node => writeBlock block q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : E × (Stack × Tape) × Compiler.Node => q := PTS.ident
  have localData := q.snd'.fst'.fst'.pair q.snd'.snd'
  exact (localData.comp pts_advance).pair (PTS.append' q.snd'.fst'.snd'
    ((q.fst'.pair localData).comp cost))

theorem pts_step : PTS M fun q : Env × (Stack × Tape) × Compiler.Node => step q.1 q.2.1 q.2.2 :=
  pts_writeBlock (block := emit) pts_emit

end HasseJump.Clique.Slots.Syntax.Orientation
