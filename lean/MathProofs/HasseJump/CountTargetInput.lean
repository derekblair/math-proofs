import MathProofs.HasseJump.CountTargetList
import MathProofs.HasseJump.CountTraceCost

/-! # Numerical inputs to the signed compiler

Weights have a sign matrix (true means negative) and binary magnitudes.
Keep the original weights for signed products. Only the numerical traversal
gets a copy with negative entries replaced by zero. Do not add priority bits.
-/

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param
open Binary (Graph Matrix Rows Word value decisions weight)
open Frontier.Transfer.Traversal (Event)

abbrev Weights := Graph × Matrix

def signed (n : ℕ) (w : Weights) : Sheets.Weight (Fin n) :=
  fun e =>
    let a : ℤ := value (weight w.2 (Binary.indices e))
    bif entry w.1 e.1.val e.2.val then -a else a

def clipped (n : ℕ) (w : Weights) : Matrix :=
  (List.range n).map fun i => (List.range n).map fun j =>
    bif entry w.1 i j then [] else weight w.2 (i,j)

theorem clipped_eq {n : ℕ} (w : Weights) (x y : Fin n) :
    value (weight (clipped n w) (x.val,y.val)) =
      SignedDecisions.clip (signed n w) (x,y) := by
  have read {A : Type} (f : ℕ → A) (z : A) (i : Fin n) :
      ((List.range n).map f).getD i.val z = f i.val := by
    rw [getD_of_lt _ (by simp),List.getElem_map,List.getElem_range]
  unfold weight clipped
  rw [read _ _ x,read _ _ y]
  simp only [SignedDecisions.clip,signed,Binary.indices,weight]
  cases entry w.1 x.val y.val with
  | false => rw [Bool.cond_false,Bool.cond_false,Int.toNat_natCast]
  | true =>
    rw [Bool.cond_true,Bool.cond_true,Binary.value]
    omega

def arcBits (n : ℕ) (g : Graph) : Word := (decisions n).map fun e => entry g e.1 e.2

def permissions (n : ℕ) (g : Graph) : Guarded.Mask :=
  (arcBits n g).map fun b => (true,b)

/-- Tip flag, routed arcs (empty at joins), ordered bag and target rows. -/
abbrev Sheet := Bool × Word × List ℕ × Rows

def sheet (n : ℕ) (e : Event) : Sheet :=
  (e.1,(bif e.1 then arcBits n e.2.1 else []),e.2.2.1,uniqueRows e.2.2.2)

def rootRows (l : List Sheet) : Rows :=
  (l.reverse.getD 0 (false,[],[],[])).2.2.2

/-- Each target is saved after the targets to its right, followed by its
negative. The root's positive copies are at odd addresses, starting at one. -/
def flags (t : Rows) : Flags :=
  let words := t.map Prod.snd
  let top := Binary.best words
  (List.range words.length).map fun j => (2*j+1,numericEq (words.getD j []) top)

abbrev Catalog := Guarded.Mask × Flags × List Sheet

def collectRows (n : ℕ) (g : Graph) (events : List Event) : Catalog :=
  let l := events.map (sheet n)
  (permissions n g,flags (rootRows l),l)

def accepted (x : Frontier.Transfer.Traversal.Input) : Catalog :=
  let p := x.val.1.code
  let g := coverRows p
  collectRows p.N g (Frontier.Transfer.Traversal.journal p.N g x.val.2.1 x.val.2.2)

def generate (p : Poset) (w : Weights) : Catalog :=
  accepted (Frontier.Transfer.Traversal.selectInput p (clipped p.code.N w))

variable {M : CostModel}

theorem pts_clipped : PTS M fun q : ℕ × Weights => clipped q.1 q.2 := by
  have sign : PTS M fun q : ((ℕ × Weights) × ℕ) × ℕ =>
      entry q.1.1.2.1 q.1.2 q.2 :=
    pts_entry PTS.fst.fst'.snd'.fst' PTS.fst.snd' PTS.snd
  have mag : PTS M fun q : ((ℕ × Weights) × ℕ) × ℕ =>
      weight q.1.1.2.2 (q.1.2,q.2) :=
    PTS.getD' (PTS.getD' PTS.fst.fst'.snd'.snd' PTS.fst.snd' []) PTS.snd []
  exact PTS.map₂ (PTS.range' PTS.fst) (PTS.map₂ (PTS.range' PTS.fst.fst')
    (PTS.cond' sign (PTS.const []) mag))

theorem pts_arcBits : PTS M fun q : ℕ × Graph => arcBits q.1 q.2 :=
  PTS.map₂ (F := fun (q : ℕ × Graph) (e : ℕ × ℕ) => entry q.2 e.1 e.2)
    (PTS.fst.comp Binary.pts_decisions) (pts_entry PTS.fst.snd' PTS.snd.fst' PTS.snd.snd')

private theorem pts_sheet : PTS M fun q : ℕ × Event => sheet q.1 q.2 := by
  have tag : PTS M fun q : ℕ × Event => q.2.1 := PTS.snd.fst'
  have bits : PTS M fun q : ℕ × Event => arcBits q.1 q.2.2.1 :=
    (PTS.fst.pair PTS.snd.snd'.fst').comp pts_arcBits
  exact tag.pair ((PTS.cond' tag bits (PTS.const [])).pair
    (PTS.snd.snd'.snd'.fst'.pair (PTS.snd.snd'.snd'.snd'.comp pts_unique)))

theorem pts_flags : PTS M flags := by
  have words : PTS M fun t : Rows => t.map Prod.snd :=
    PTS.map₂ (F := fun _ (e : State × Word) => e.2) PTS.ident PTS.snd.snd'
  have j : PTS M fun q : Rows × ℕ => q.2 := PTS.snd
  have test := ((PTS.getD' (pts_up words) j []).pair
    (pts_up (words.comp Binary.pts_best))).comp pts_numericEq
  exact PTS.map₂ (F := fun (t : Rows) (j : ℕ) => (2*j+1,
    numericEq ((t.map Prod.snd).getD j []) (Binary.best (t.map Prod.snd))))
    (PTS.range' (PTS.length' words))
    ((((PTS.const 2).mul j).add (PTS.const 1)).pair test)

theorem pts_collectRows :
    PTS M fun q : ℕ × Graph × List Event => collectRows q.1 q.2.1 q.2.2 := by
  have bits : PTS M fun q : ℕ × Graph × List Event => arcBits q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp pts_arcBits
  have root := PTS.map₂ (F := fun _ b => (true,b)) bits ((PTS.const true).pair PTS.snd)
  have l : PTS M fun q : ℕ × Graph × List Event => q.2.2.map (sheet q.1) :=
    PTS.map₂ (F := fun (q : ℕ × Graph × List Event) e => sheet q.1 e) PTS.snd.snd'
      ((PTS.fst.fst'.pair PTS.snd).comp pts_sheet)
  have last := PTS.getD' (Frontier.pts_reverse l) (PTS.const 0) (false,[],[],[])
  exact root.pair ((last.snd'.snd'.snd'.comp pts_flags).pair l)

end HasseJump.CountProgram.Targets
