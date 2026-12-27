import MathProofs.HasseJump.CountWindowQuery

/-! # Every cover score and its conditioned count in one pass

Feed the generated ordered words to the output tests as well as to the
row generator. Return the words alongside the counts. Neither a list of
requests nor an upper bound on the score magnitudes is required.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Targets (Source signed)
open Binary (Word value)
open Scores (Pair)
open SignedDecisions (Selection bit score)
open PrefixRank (fiber)

abbrev PrefixInput := Source × Word

private def readAll (x : PrefixInput × Raw) : List Pair × List Word :=
  let zs := x.2.2
  let d := fromRaw x.2
  (zs,histogram (attach emitProgram (x.1.1,zs) d) x.1.2)

def spectrum (x : PrefixInput) := readAll (x,raw x.1)

theorem spectrum_eq (s : Source) (bits : Word) :
    let zs := (windowOf s).sort (· ≤ ·)
    let out := spectrum (s,bits)
    out.1.map Scores.decode = zs ∧
      out.2.map value = zs.map fun z =>
        (fiber bit (family s.1 (signed s.1.code.N s.2) z) (decisions s.1 bits)).card := by
  have order : (Scores.ordered s).map Scores.decode = (windowOf s).sort (· ≤ ·) :=
    Scores.ordered_eq s
  refine ⟨order,?_⟩
  change (histogram (buildPacket (s,Scores.ordered s)) bits).map value = _
  rw [buildPacket_eq,trimmed_counts]
  exact congrArg (fun zs : List ℤ => zs.map fun z =>
    (fiber bit (family s.1 (signed s.1.code.N s.2) z) (decisions s.1 bits)).card) order

/-- Even before conditioning, every feasible score has a column.
The converse can fail because the window allows repeated heads. -/
theorem spectrum_covers (s : Source) (bits : Word) (S : Selection (Fin s.1.code.N))
    (h : Feasible (coversB s.1.code.rel) S) :
    score (signed s.1.code.N s.2) S ∈ (spectrum (s,bits)).1.map Scores.decode := by
  rw [(spectrum_eq s bits).1,Finset.mem_sort]
  exact (mem_onArcs (coversB s.1.code.rel) (signed s.1.code.N s.2) _).mpr
    ⟨S,h.2.1,h.1,rfl⟩

private theorem pts_readAll {M : CostModel} : PTS M readAll := by
  have zs : PTS M fun x : PrefixInput × Raw => x.2.2 := PTS.snd.snd'
  have d : PTS M fun x : PrefixInput × Raw => fromRaw x.2 := PTS.snd.comp pts_expand
  have p := ((PTS.fst.fst'.pair zs).pair d).comp (pts_attach pts_emitProgram)
  exact zs.pair ((p.pair PTS.fst.snd').comp pts_histogram)

theorem spectrum_time (M : CostModel) :
    ∃ (t : PrefixInput → ℕ) (C e : ℕ), M.Runs spectrum t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1 * (Scores.measure x.1 + csize x.2 + 1))^e := by
  let D := fun x : PrefixInput => Scores.measure x.1 + csize x.2
  have self : PolyIn D D := PolyIn.self
  have src : PolyIn (fun x : PrefixInput => Scores.measure x.1) D :=
    self.mono fun _ => Nat.le_add_right _ _
  have arg : PolyIn (fun x : PrefixInput => csize x.2) D :=
    self.mono fun _ => Nat.le_add_left _ _
  have size : PolyIn csize D :=
    ((PolyIn.comp (f := Prod.fst) Scores.input_poly src).add arg).add (PolyIn.const 1)
  exact rawPipeline (src := Prod.fst) (post := readAll) PTS.fst size
    (fun _ => Nat.le_add_right _ _) pts_readAll

end HasseJump.CountProgram.Window.Catalog
