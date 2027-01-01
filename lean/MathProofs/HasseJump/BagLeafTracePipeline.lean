import MathProofs.HasseJump.BagLeafTraceCompile
import MathProofs.HasseJump.BagLeafTraceTime

/-! # From an ordered list and a local predicate to the first postorder tape -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
open HasseTreedepth Param Interior

variable {A X : Type} {same : X × X → Bool} {check : A × X × List X → Bool}
  {M : CostModel}

def lookup (same : X × X → Bool) (check : A × X × List X → Bool) (q : (A × List X) × X) :=
  Trace.recover (make same check q.1,address same q.1.2 q.2)

theorem lookup_eq {n : ℕ} {c : Config n} {L : List (Cell n)} {a : A} {f : Cell n → X}
    (ok : Correct c L f a same check) (v : Cell n) :
    lookup same check ((a,L.map f),f v) =
      if v ∈ (scan c L).keys then (true,Trace.write (fun x => L.idxOf x) ((scan c L).read v))
      else (false,[]) := by
  unfold lookup
  rw [make_eq ok,address_eq ok.eq,Trace.recover_eq]

variable [Code A] [Code X]

theorem pts_address (eq : PTS M same) :
    PTS M fun q : List X × X => address same q.1 q.2 := by
  have bit : PTS M fun q : (List X × X) × X => same (q.2,q.1.2) :=
    (PTS.snd.pair PTS.fst.snd').comp eq
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  exact HasseJump.Certificate.pts_idx (PTS.map₂ (F := fun (q : List X × X) x =>
    (same (x,q.2)).toNat) PTS.fst (bit.comp num)) (PTS.const 1)

theorem pts_family : PTS M (@family X) := by
  have one : PTS M fun L : List X => L.map fun x => [x] :=
    PTS.map' (PTS.cons' PTS.ident (PTS.const []))
  have pair : PTS M fun q : List X × X => q.1.map fun y => [q.2,y] :=
    PTS.map₂ (F := fun (q : List X × X) y => [q.2,y]) PTS.fst
      (PTS.cons' PTS.fst.snd' (PTS.cons' PTS.snd (PTS.const [])))
  have two : PTS M fun L : List X => L.flatMap fun x => L.map fun y => [x,y] :=
    PTS.flatMap₂ (F := fun (L : List X) x => L.map fun y => [x,y]) PTS.ident pair
  exact PTS.cons' (PTS.const []) (PTS.append' one two)

theorem pts_line (eq : PTS M same) (ok : PTS M check) :
    PTS M fun q : (A × List X) × X => makeLine same check q.1 q.2 := by
  have tag := pts_address eq
  have rule : PTS M fun q : ((A × List X) × X) × List X => check (q.1.1.1,q.1.2,q.2) :=
    (PTS.fst.fst'.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp ok
  have pass := PTS.filter₂ (P := fun (q : (A × List X) × X) k => check (q.1.1,q.2,k))
    (PTS.fst.snd'.comp pts_family) rule
  have renumber : PTS M fun q : ((A × List X) × X) × List X =>
      q.2.map (address same q.1.1.2) :=
    PTS.map₂ (F := fun (q : ((A × List X) × X) × List X) => address same q.1.1.2) PTS.snd
      ((PTS.fst.fst'.fst'.snd'.pair PTS.snd).comp tag)
  exact ((PTS.fst.snd'.pair PTS.snd).comp tag).pair (PTS.map₂
    (F := fun (q : (A × List X) × X) xs => xs.map (address same q.1.2)) pass renumber)

theorem pts_make (eq : PTS M same) (ok : PTS M check) : PTS M (make same check) :=
  PTS.map₂ (F := makeLine same check) PTS.snd (pts_line eq ok)

theorem pts_lookup (eq : PTS M same) (ok : PTS M check) : PTS M (lookup same check) :=
  ((PTS.fst.comp (pts_make eq ok)).pair
    ((PTS.fst.snd'.pair PTS.snd).comp (pts_address eq))).comp Trace.pts_recover

theorem lookup_time (eq : PTS M same) (ok : PTS M check) :
    ∃ τ, M.Runs (lookup same check) τ ∧ PolyIn τ csize := (pts_lookup eq ok).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
