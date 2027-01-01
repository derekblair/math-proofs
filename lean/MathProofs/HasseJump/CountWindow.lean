import MathProofs.HasseJump.CountTemplate

/-! # Signed separator programs for a whole score window

Here the rows run over all states and scores in a finite set. A change
of the requested score changes only the flags at the root. The program
itself is independent of both the requested score and the prefix.
-/

namespace HasseJump.CountProgram.Window
open HasseTreedepth Param Builder Guarded Sheets
open Binary (Word value pairs)
open SignedDecisions (Selection bit)
open PrefixRank (fiber)
open scoped Classical
noncomputable section

variable {V : Type} (H : Finset ℤ)

def rows : Layout V := fun s _ => keyList s.root.length H

theorem expansion [DecidableEq V] [Fintype V] (rule : Rule V) (w : Weight V)
    (s : Frontier.Schedule V) (E : Arcs V) :
    evaluate rule w H s E = (rows H s E).map fun u =>
      (u,stageFor rule w (evaluate rule w H) s E (point u)) := by
  cases s <;> simp only [evaluate,Sheets.store,rows,Frontier.Schedule.root,stageFor]

variable (P : Poset) (v : Weight (Fin P.code.N))

def family (z : ℤ) : Finset (Selection (Fin P.code.N)) :=
  Finset.univ.filter fun S =>
    Feasible (coversB P.code.rel) S ∧ SignedDecisions.score v S = z

def block : Guarded.Block Row :=
  buildRows (pairs P.code.N) v (rows H) (selected P) (coversB P.code.rel) []

def rootFlags (b : Guarded.Block Row) (xs : List Row) (z : ℤ) : Flags :=
  xs.map fun r => (b.1.length+1-(b.2 r).1,decide (r.2 = z))

def flags (z : ℤ) : Flags :=
  rootFlags (block H P v) (rows H (selected P) (coversB P.code.rel)) z

def single (z : ℤ) : Template :=
  (P.code.N,rootMask (pairs P.code.N) (coversB P.code.rel),(block H P v).1,flags H P v z)

def decisions (bits : Word) := ((pairs P.code.N).zip bits).reverse

theorem reads (z : ℤ) (bits : Word) :
    let d := decisions P bits
    let C := coversB P.code.rel
    let q := instantiate (single H P v z) bits
    Reads q.2.1 q.2.2 (evaluate (fixes d) v H (selected P) C)
      (fun r => atLevel C d z r.1 r.2) := by
  let d := decisions P bits
  let C := coversB P.code.rel
  let b := block H P v
  let rule := fixes d
  let t := evaluate rule v H
  let wire := fun u : Row × ℤ =>
    (b.1.length+1-(b.2 u.1).1,decide (u.1.2 = z) && allows bits (rootMask (pairs P.code.N) C))
  have cert := (assembleFor_spec rule v (rows H) t (expansion H rule v)
    (selected P) C (strip bits []) (Keeps.refl [])).2
  have eq : readBlock bits b = assembleFor rule v (rows H) (selected P) C (strip bits []) :=
    read_buildRows (pairs P.code.N) v (rows H) bits (selected P) C []
  rw [← eq] at cert
  dsimp only
  rw [expansion]
  refine ⟨wire,?_,?_⟩
  · simp only [instantiate,single,screen,flags,rootFlags,List.map_map,Function.comp_def,wire,b,C]
  · intro u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    refine ⟨?_,?_⟩
    · have cell := (cert r hr).1.2
      simp only [readBlock,addr,strip,List.length_map] at cell
      exact cell
    · simp [wire,atLevel,allows_root,decisions,C]
      exact ite_cond_congr rfl

theorem exact_bin (span : Spans v H) (z : ℤ) (bits : Word) :
    let q := instantiate (single H P v z) bits
    value (finish P.code.N q.2.1 q.2.2) = (fiber bit (family P v z) (decisions P bits)).card := by
  let d := decisions P bits
  refine finish_eq (n := P.code.N) (reads H P v z bits) ?_ ?_
  · change query P v d H z = ((fiber bit (family P v z) d).card : ℤ)
    rw [query_eq P v d H span,SignedDecisions.mass_eq]
    apply congrArg (fun n : ℕ => (n : ℤ))
    apply congrArg Finset.card
    ext S
    simp only [PrefixRank.mem_fiber,family,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]
  · have h := Clique.Slots.family_bound (E := coversB P.code.rel)
      (fiber bit (family P v z) d)
      (fun _ m => (Finset.mem_filter.mp ((PrefixRank.mem_fiber _ _).mp m).1).2.1)
    simpa only [Fintype.card_fin] using h

theorem count_bin (span : Spans v H) (z : ℤ) (bits : Word) :
    value (Guarded.count (single H P v z) bits) =
      (fiber bit (family P v z) (decisions P bits)).card := by
  refine reply_eq (n := P.code.N) (q := instantiate (single H P v z) bits) rfl (exact_bin H P v span z bits) ?_
  have h := Finset.card_le_univ (fiber bit (family P v z) (decisions P bits))
  simpa only [Selection,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul] using h

theorem index_bin (span : Spans v H) (z : ℤ) :
    let t := single H P v z
    let bits := fun S : Selection (Fin P.code.N) => (pairs P.code.N).map fun e => bit e S
    let rank := fun S => (Guarded.index t false (bits S)).2
    let recover := fun i => (Guarded.index t true i).1
    let F := family P v z
    (∀ S ∈ F, value (rank S) < F.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < F.card → ∃ S ∈ F, value (rank S) = value i ∧ recover i = bits S := by
  have h := inverse_family P.code.N (instantiate (single H P v z)) (family P v z)
    (fun d => (fiber bit (family P v z) d).card) (fun _ => rfl)
    (fun w _ => count_bin H P v span z w)
  dsimp only at h
  rw [PrefixRank.fiber_nil] at h
  exact h

end
end HasseJump.CountProgram.Window
