import MathProofs.HasseJump.CountWindowCatalog

/-! # Relative addresses and tests for all requested scores

The last sheet supplies the root rows. The positive address at position
j is 2j+1 even for empty sums. Query words need no normalization.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Sheets (Arcs Row Weight keyList selected)
open Scores (Pair)
open Targets (Source signed)

def root (l : List Sheet) : List Key :=
  (l.reverse.getD 0 (false,[],[],[])).2.2.2

private theorem last_map (l : List Sheet) :
    (root l).map decode =
      ((l.map unpack).reverse.getD 0 (false,[],[],[])).2.2.2 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l t _ => simp [root,unpack]

theorem root_eq (s : Source) :
    (root (generate s).2).map decode =
      keyList (selected s.1).root.length (windowOf s) := by
  rw [last_map,(generate_eq s).2]
  generalize selected s.1 = tree
  cases tree <;> simp [schedule,Frontier.Schedule.root]

def test (t : List Key) (z : Pair) : Flags :=
  let scores := t.map Prod.snd
  (List.range scores.length).map fun j => (2*j+1,Scores.equal (scores.getD j ([],[])) z)

private theorem test_eq (t : List Key) (xs : List Row) (z : Pair) (b : Guarded.Block Row)
    (rows : t.map decode = xs)
    (addr : ∀ j (hj : j < xs.length), b.1.length+1-(b.2 xs[j]).1 = 2*j+1) :
    test t z = rootFlags b xs (Scores.decode z) := by
  subst xs
  apply List.ext_getElem
  · simp only [test,rootFlags,List.length_map,List.length_range]
  intro j hj _
  have lt : j < t.length := by simpa only [test,List.length_map,List.length_range] using hj
  have pos := addr j (by simpa only [List.length_map] using lt)
  simp only [List.getElem_map] at pos
  simp only [test,rootFlags,List.getElem_map,List.getElem_range,pos]
  rw [getD_of_lt ([],[]) (by simpa only [List.length_map] using lt),List.getElem_map]
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  exact (Scores.equal_iff _ _).trans decide_eq_true_iff.symm

private theorem address {n : ℕ} (H : Finset ℤ) (v : Weight (Fin n))
    (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n)) (j : ℕ)
    (hj : j < (keyList s.root.length H).length) :
    let b := Guarded.buildRows (Binary.pairs n) v (rows H) s E []
    b.1.length+1-(b.2 (keyList s.root.length H)[j]).1 = 2*j+1 := by
  have nd := Sheets.keyList_nodup s.root.length H
  cases s <;> rw [Guarded.buildRows] <;> exact Guarded.emit_address _ _ _ nd j hj

def outputs (d : Data) (zs : List Pair) := zs.map (test (root d.2))

theorem outputs_eq (s : Source) (zs : List Pair) :
    outputs (generate s) zs = (zs.map Scores.decode).map
      (flags (windowOf s) s.1 (effective s.1 (signed s.1.code.N s.2))) := by
  rw [outputs,List.map_map]
  apply List.map_congr_left
  intro z _
  exact test_eq _ _ z _ (root_eq s)
    (address (windowOf s) (effective s.1 (signed s.1.code.N s.2))
      (selected s.1) (coversB s.1.code.rel))

abbrev Request := Source × List Pair
abbrev PlanData := Guarded.Mask × List Flags × List Sheet

def finish (d : Data) (zs : List Pair) : PlanData := (d.1,outputs d zs,d.2)

def prepare (q : Request) := finish (generate q.1) q.2

/-- Combine permissions and score flags with the emitted instructions. -/
def complete (n : ℕ) (d : PlanData) (p : Guarded.Program) : Packet :=
  (n,d.1,p,d.2.1)

theorem complete_eq (q : Request) :
    let v := signed q.1.1.code.N q.1.2
    let p := trimmed q.1.1 v (q.2.map Scores.decode)
    complete q.1.1.code.N (prepare q) p.2.2.1 = p := by
  simp only [trimmed,compile_eq,complete,prepare,finish,outputs_eq,(generate_eq q.1).1,
    packet,windowOf]

end HasseJump.CountProgram.Window.Catalog
