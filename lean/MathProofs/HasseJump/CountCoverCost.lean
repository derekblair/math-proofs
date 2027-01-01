import MathProofs.HasseJump.CountCoverScores
import MathProofs.HasseJump.CountSparseCost
import MathProofs.HasseJump.CountTargetCost

/-! # Forming the cover window directly from the order and signed weights -/

namespace HasseJump.CountProgram.Window.Scores
open HasseTreedepth Param
open Targets (Source Weights signed)
open Binary (weight)

def erase (P : Poset) (w : Weights) : Weights :=
  let g := coverRows P.code
  let xs := List.range P.code.N
  (w.1,xs.map fun i => xs.map fun j => bif entry g i j then weight w.2 (i,j) else [])

def input (s : Source) : Input := (s.1.code.N,erase s.1 s.2)

def covered (s : Source) := generate (input s)

theorem erase_eq (P : Poset) (w : Weights) :
    signed P.code.N (erase P w) = effective P (signed P.code.N w) := by
  have get {A : Type} (f : ℕ → A) (z : A) (i : Fin P.code.N) :
      ((List.range P.code.N).map f).getD i.val z = f i.val := by
    rw [getD_of_lt _ (by simp),List.getElem_map,List.getElem_range]
  funext e
  rcases e with ⟨i,j⟩
  have h : weight (erase P w).2 (i.val,j.val) =
      (bif coversB P.code.rel i j then weight w.2 (i.val,j.val) else []) := by
    let row := fun x => (List.range P.code.N).map fun y =>
      bif entry (coverRows P.code) x y then weight w.2 (x,y) else []
    change (((List.range P.code.N).map row).getD i.val []).getD j.val [] = _
    rw [get row [] i]
    unfold row
    rw [get _ [] j,entry_coverRows P.code i j]
  have sign : (erase P w).1 = w.1 := rfl
  simp only [effective,onArcs,signed,Binary.indices,h,sign]
  cases coversB P.code.rel i j <;> cases entry w.1 i.val j.val <;> simp [Binary.value]

theorem covered_eq (s : Source) :
    support (covered s) = sparse (effective s.1 (signed s.1.code.N s.2)) := by
  rw [covered,generate_eq]
  change sparse (signed s.1.code.N (erase s.1 s.2)) = _
  rw [erase_eq]

theorem pts_input {M : CostModel} : PTS M input := by
  have p : PTS M fun s : Source => s.1.code := PTS.fst.comp pts_posetCode
  have n := p.comp pts_N
  have g := p.comp pts_coverRows
  have bit : PTS M fun q : (Source × ℕ) × ℕ =>
      entry (coverRows q.1.1.1.code) q.1.2 q.2 :=
    pts_entry (pts_up (pts_up g)) PTS.fst.snd' PTS.snd
  have mag : PTS M fun q : (Source × ℕ) × ℕ => weight q.1.1.2.2 (q.1.2,q.2) :=
    PTS.getD' (PTS.getD' PTS.fst.fst'.snd'.snd' PTS.fst.snd' []) PTS.snd []
  have rows : PTS M fun s : Source => (erase s.1 s.2).2 :=
    PTS.map₂ (PTS.range' n) (PTS.map₂ (PTS.range' (pts_up n))
      (PTS.cond' bit mag (PTS.const [])))
  exact n.pair (PTS.snd.fst'.pair rows)

def measure (s : Source) := Targets.extent s + count (input s)

theorem measure_eq (s : Source) :
    measure s = s.1.code.N + csize s.2 +
      (sparse (effective s.1 (signed s.1.code.N s.2))).card := by
  change s.1.code.N + csize s.2 + (sparse (signed s.1.code.N (erase s.1 s.2))).card = _
  rw [erase_eq]

theorem input_poly : PolyIn (fun s : Source => csize s) measure := by
  have self : PolyIn measure measure := PolyIn.self
  exact PolyIn.comp (f := fun s : Source => s) Targets.input_size
    (self.mono fun _ => Nat.le_add_right _ _)

private theorem extent_poly (M : CostModel) : PolyIn (fun s => extent (input s)) measure := by
  have data := PolyIn.comp (f := fun s : Source => s) (pts_input (M := M)).2 input_poly
  have self : PolyIn measure measure := PolyIn.self
  refine (data.add self).mono fun s => ?_
  change (input s).1 + csize (input s).2 + count (input s) ≤
    csize ((input s).1,(input s).2) + (Targets.extent s + count (input s))
  rw [csize_prod (input s).1 (input s).2,csize_nat]
  omega

theorem covered_cost (M : CostModel) :
    (∃ t, M.Runs covered t ∧ PolyIn t measure) ∧
      PolyIn (fun s => csize (covered s)) measure := by
  have room := extent_poly M
  obtain ⟨_,prep,p⟩ := (pts_input (M := M)).1
  obtain ⟨_,run,r⟩ := generate_time M
  have execute := M.comp prep run
  exact ⟨⟨_,execute,(PolyIn.comp (f := fun s : Source => s) p input_poly).add
    (PolyIn.comp (f := input) r room)⟩,PolyIn.comp (f := input) size_poly room⟩

end HasseJump.CountProgram.Window.Scores
