import MathProofs.HasseJump.CountWindowQuery
import MathProofs.HasseJump.AutomaticCost

/-! # Counts and indices by cardinality directly from the order

Unit weights bound the cover window by n+1. Request every size from
zero through n, so the column index equals the size even for a size
which is absent from the internal window. The order supplies n.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Frontier.Transfer.Traversal (units scores_units pts_units)
open Binary (Word value pairs)
open Targets (Weights signed)
open SignedDecisions (Selection bit)
open PrefixRank (fiber)

def unitWeights (n : ℕ) : Weights := ([],units n)

theorem unitWeights_eq (n : ℕ) : signed n (unitWeights n) = fun _ => 1 := by
  funext e
  have sign : entry [] e.1.val e.2.val = false := by simp [entry]
  simp only [signed,unitWeights,sign,Bool.cond_false]
  change (Binary.scores n (units n) e : ℤ) = 1
  rw [scores_units,Nat.cast_one]

def sizeLabel (j : ℕ) : Scores.Pair :=
  (((List.range j).map fun _ => [true]).foldl Binary.add [],[])

theorem sizeLabel_eq (j : ℕ) : Scores.decode (sizeLabel j) = (j : ℤ) := by
  have ones (l : List ℕ) : ((l.map fun _ => [true]).map value).sum = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons]
      exact Nat.add_comm 1 l.length
  simp only [sizeLabel,Scores.decode,Binary.sum_words,ones,List.length_range,value,zero_add,
    Nat.cast_zero,sub_zero]

def sizeRequest (P : Poset) : Request :=
  ((P,unitWeights P.code.N),(List.range (P.code.N+1)).map sizeLabel)

theorem sizeWindow (P : Poset) : (windowOf (sizeRequest P).1).card ≤ P.code.N+1 := by
  have span : Sheets.Spans (fun _ : Fin P.code.N × Fin P.code.N => 1) (Sheets.sizes P.code.N) := by
    simpa only [Fintype.card_fin] using (Sheets.sizes_span (V := Fin P.code.N))
  simp only [windowOf,sizeRequest,unitWeights_eq,effective]
  have sub := (onArcs_subset (coversB P.code.rel) (fun _ => 1)).trans (sparse_le _ span)
  exact (Finset.card_le_card sub).trans (Sheets.sizes_bound _)

def sizeCounts (P : Poset) (bits : Word) := counts (sizeRequest P) bits

def sizeCursor (P : Poset) (u : Argument) := cursor (sizeRequest P) u

open scoped Classical in
private theorem size_family (P : Poset) (j : ℕ) :
    family P (signed P.code.N (unitWeights P.code.N)) (Scores.decode (sizeLabel j)) =
      (Finset.univ.filter fun S : Sheets.Arcs (Fin P.code.N) =>
        Feasible (coversB P.code.rel) S ∧ cardRel S = j) := by
  ext S
  simp only [family,unitWeights_eq,sizeLabel_eq,Finset.mem_filter]
  rw [Sheets.unit_score,Int.ofNat_inj]

open scoped Classical in
theorem sizeCounts_eq (P : Poset) (bits : Word) :
    (sizeCounts P bits).map value =
      (List.range (P.code.N+1)).map fun j =>
        (fiber bit (Finset.univ.filter fun S : Sheets.Arcs (Fin P.code.N) =>
          Feasible (coversB P.code.rel) S ∧ cardRel S = j) (decisions P bits)).card := by
  rw [sizeCounts,counts_eq]
  simp only [sizeRequest,List.map_map,Function.comp_def,size_family]

open scoped Classical in
theorem sizeCursor_spec (P : Poset) (j : ℕ) (hj : j ≤ P.code.N) :
    let bits := fun S : Selection (Fin P.code.N) => (pairs P.code.N).map fun e => bit e S
    let rank := fun S => (sizeCursor P (j,false,bits S)).2
    let recover := fun i => (sizeCursor P (j,true,i)).1
    let F := Finset.univ.filter fun S : Sheets.Arcs (Fin P.code.N) =>
      Feasible (coversB P.code.rel) S ∧ cardRel S = j
    (∀ S ∈ F, value (rank S) < F.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < F.card → ∃ S ∈ F, value (rank S) = value i ∧ recover i = bits S := by
  have h := cursor_spec (sizeRequest P) j (by
    simp only [sizeRequest,List.length_map,List.length_range]
    exact Nat.lt_succ_of_le hj)
  simp only [sizeRequest,List.getElem_map,List.getElem_range,size_family] at h
  exact h

variable {M : CostModel} {A B : Type} [Code A] [Code B]

theorem pts_sizeRequest : PTS M sizeRequest := by
  have n : PTS M fun P : Poset => P.code.N := pts_posetCode.comp pts_N
  have w : PTS M fun P : Poset => unitWeights P.code.N :=
    (PTS.const []).pair (n.comp pts_units)
  have ones : PTS M fun j : ℕ => (List.range j).map fun _ => [true] :=
    PTS.map₂ (F := fun _ _ => [true]) PTS.range (PTS.const [true])
  have label : PTS M sizeLabel := (ones.comp Binary.pts_sum).pair (PTS.const [])
  exact (PTS.ident.pair w).pair ((PTS.range' (n.add (PTS.const 1))).comp (PTS.map' label))

private theorem size_time {post : Packet × A → B} (p : PTS M post) :
    ∃ (t : Poset × A → ℕ) (C e : ℕ),
      M.Runs (fun x : Poset × A => post (buildPacket (sizeRequest x.1),x.2)) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1 * (x.1.code.N + csize x.2 + 1))^e := by
  let D := fun x : Poset × A => x.1.code.N + csize x.2
  have self : PolyIn D D := PolyIn.self
  have n : PolyIn (fun x : Poset × A => x.1.code.N) D := self.mono fun _ => Nat.le_add_right _ _
  have arg : PolyIn (fun x : Poset × A => csize x.2) D := self.mono fun _ => Nat.le_add_left _ _
  have size : PolyIn csize D :=
    ((PolyIn.comp (f := Prod.fst) polyIn_csize_posets n).add arg).add (PolyIn.const 1)
  have q : PTS M fun x : Poset × A => sizeRequest x.1 := PTS.fst.comp pts_sizeRequest
  have weights := PolyIn.comp (f := fun x : Poset × A => x) q.fst'.snd'.2 size
  have room : PolyIn (fun x : Poset × A => Scores.measure (sizeRequest x.1).1) D := by
    refine ((n.add weights).add (n.add (PolyIn.const 1))).mono fun x => ?_
    rw [Scores.measure_eq]
    exact Nat.add_le_add_left (sizeWindow x.1) _
  let make := fun y : (Poset × A) × Raw => attach emitProgram (sizeRequest y.1.1) (fromRaw y.2)
  have pack : PTS M make :=
    ((pts_up q).pair (PTS.snd.comp pts_expand)).comp (pts_attach pts_emitProgram)
  exact rawPipeline (src := fun x : Poset × A => (sizeRequest x.1).1)
    (post := fun y => post (make y,y.1.2)) q.fst' size room ((pack.pair PTS.fst.snd').comp p)

theorem sizeCounts_time (M : CostModel) :
    ∃ (t : Poset × Word → ℕ) (C e : ℕ),
      M.Runs (fun x : Poset × Word => sizeCounts x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1 * (x.1.code.N + csize x.2 + 1))^e :=
  size_time pts_histogram

theorem sizeCursor_time (M : CostModel) :
    ∃ (t : Poset × Argument → ℕ) (C e : ℕ),
      M.Runs (fun x : Poset × Argument => sizeCursor x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1 * (x.1.code.N + csize x.2 + 1))^e :=
  size_time pts_indexed

end HasseJump.CountProgram.Window.Catalog
