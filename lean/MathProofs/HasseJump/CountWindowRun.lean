import MathProofs.HasseJump.CountWindowSeed
import MathProofs.HasseJump.CountWindowTime
import MathProofs.HasseJump.CountTargetInput

/-! # Executable score windows from a poset and signed weights

Generate every row without weak-order enumeration. The numerical
witnesses are unnecessary for this layout. From the schedule invariant
we use only the distinctness of the bags and the endpoints at tips.
-/

namespace HasseJump.CountProgram.Window
open HasseTreedepth Param Sheets Guarded
open Binary (Word pairs value)
open Frontier.Schedule (route)
open SignedDecisions (Selection bit)
open PrefixRank (fiber)

section
variable {V : Type} [DecidableEq V] [Fintype V] (H : Finset ℤ) (keys : List (V × V))
    (w : Weight V)

def emitTree : Frontier.Schedule V → Arcs V → Program → Guarded.Block Row
  | .tip b, E, p => emit p (leaf w keys b E) (keyList b.length H)
  | .fork b ls l r, E, p =>
    let left := emitTree l (fun x y => E x y && route ls x y) p
    let right := emitTree r (fun x y => E x y && !route ls x y) left.1
    let xs := keyList l.root.length H
    let ys := keyList r.root.length H
    emit right.1 (fun u => Guarded.mark [] (joinTerms w b l.root r.root xs ys left.2 right.2 u))
      (keyList b.length H)

theorem emitTree_eq (s : Frontier.Schedule V) (E : Arcs V) (p : Program) (ok : Ready w s E) :
    emitTree H keys w s E p = buildRows keys w (rows H) s E p := by
  induction s generalizing E p with
  | tip b =>
    cases ok with
    | leaf nd sub _ =>
      simp only [emitTree,buildRows,leaf_eq w keys b E nd sub,rows,Frontier.Schedule.root]
  | fork b ls l r il ir =>
    cases ok with
    | join nd _ left right =>
      have hl := il _ p left
      have hr := ir _ (buildRows keys w (rows H) l (fun x y => E x y && route ls x y) p).1 right
      simp only [emitTree,buildRows,hl,hr]
      rw [joinTerms_eq w b l.root r.root _ _ _ _ nd]
      rfl

end

variable (H : Finset ℤ) (P : Poset) (v : Weight (Fin P.code.N))

def compile (zs : List ℤ) : Packet :=
  let keys := pairs P.code.N
  let C := coversB P.code.rel
  let s := selected P
  let b := emitTree H keys v s C []
  let xs := keyList s.root.length H
  (P.code.N,rootMask keys C,b.1,zs.map (rootFlags b xs))

theorem compile_eq (zs : List ℤ) : compile H P v zs = packet H P v zs := by
  have sound := selected_sound P (fun _ _ => True) v _ (window_span v)
  have ok := sound.ready (coversB P.code.rel)
    (fun _ _ e => ⟨Finset.mem_univ _,Finset.mem_univ _,of_decide_eq_true e⟩)
  have eq := emitTree_eq H (pairs P.code.N) v (selected P) (coversB P.code.rel) [] ok
  simp only [compile,eq,packet,flags,block,rows]

theorem compile_size (span : Spans v H) (zs : List ℤ) :
    csize (compile H P v zs) ≤ budget P.code.N (Builder.bagBound P) H.card zs.length := by
  rw [compile_eq]
  exact packet_size H P v span zs

theorem compiled_counts (span : Spans v H) (zs : List ℤ) (bits : Word) :
    (histogram (compile H P v zs) bits).map value =
      zs.map fun z => (fiber bit (family P v z) (decisions P bits)).card := by
  rw [compile_eq]
  exact histogram_eq H P v span zs bits

theorem compiled_index (span : Spans v H) (zs : List ℤ) (j : ℕ) (hj : j < zs.length) :
    let x := compile H P v zs
    let bits := fun S : Selection (Fin P.code.N) => (pairs P.code.N).map fun e => bit e S
    let rank := fun S => (indexed x j false (bits S)).2
    let recover := fun i => (indexed x j true i).1
    let F := family P v zs[j]
    (∀ S ∈ F, value (rank S) < F.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < F.card → ∃ S ∈ F, value (rank S) = value i ∧ recover i = bits S := by
  simp only [compile_eq,indexed,column_eq H P v zs j hj]
  exact index_bin H P v span zs[j]

def bySize (bits : Word) :=
  histogram (compile (sizes P.code.N) P (fun _ => 1) (levels P.code.N)) bits

def byScore (w : Targets.Weights) (bits : Word) :=
  let f := Targets.signed P.code.N w
  histogram (compile (window f) P f (interval f)) bits

open scoped Classical in
theorem bySize_eq (bits : Word) :
    (bySize P bits).map value =
      (List.range (P.code.N+1)).map fun j =>
        (fiber bit (Finset.univ.filter fun S : Arcs (Fin P.code.N) =>
          Feasible (coversB P.code.rel) S ∧ cardRel S = j) (decisions P bits)).card := by
  rw [bySize,compile_eq]
  exact cardinalities P bits

theorem byScore_eq (w : Targets.Weights) (bits : Word) :
    let f := Targets.signed P.code.N w
    (byScore P w bits).map value =
      (interval f).map fun z => (fiber bit (family P f z) (decisions P bits)).card := by
  simp only [byScore,compile_eq]
  exact all_scores P _ bits

end HasseJump.CountProgram.Window
