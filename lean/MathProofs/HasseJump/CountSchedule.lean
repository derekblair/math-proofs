import MathProofs.HasseJump.CountTerms
import MathProofs.HasseJump.CountIndex

/-! # From the selected separator schedule to a signed arithmetic job

The compiler reads the unconditioned numerical targets at each node.
It never inspects the integer coefficients of either child. The functions
that enumerate orders and target rows are finite specifications.
-/

namespace HasseJump.CountProgram.Builder
open Sheets Frontier.Schedule HasseTreedepth Param
open Binary (Word pairs value)
open scoped Classical
noncomputable section

section Schedule
variable {V : Type} [DecidableEq V] [Fintype V] (rule : Rule V) (w : Weight V)

def layout (s : Frontier.Schedule V) (E : Arcs V) : List Row :=
  (targets (s.eval (SignedDecisions.clip w) E)).toList

/-- The semantic coefficient before pruning. Only the correctness proof
uses this function. -/
def stage : Frontier.Schedule V → Arcs V → SumTable
  | .tip b, E => model rule w b.toFinset b E
  | .fork b ls l r, E =>
    let left := read (optimal rule w l fun x y => E x y && route ls x y)
    let right := read (optimal rule w r fun x y => E x y && !route ls x y)
    let first := Sheets.attach b l.root (overlap b l.root) (model rule w b.toFinset b noArcs) left
    Sheets.attach b r.root (overlap b r.root) first right

theorem as_rows (s : Frontier.Schedule V) (E : Arcs V) :
    optimal rule w s E = (layout w s E).map fun x => (x,stage rule w s E (point x)) := by
  cases s <;> simp only [optimal,prune,layout,stage]

def assemble : Frontier.Schedule V → Arcs V → Plan → Batch Row
  | .tip b, E, p =>
    batch p (tipLine rule w b E) (layout w (.tip b) E)
  | .fork b ls l r, E, p =>
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    let left := assemble l U p
    let right := assemble r W left.1
    batch right.1
      (forkLine rule w b l.root r.root (layout w l U) (layout w r W) left.2 right.2)
      (layout w (.fork b ls l r) E)

theorem assemble_spec (s : Frontier.Schedule V) (E : Arcs V) (p : Plan) (base : Keeps [] p) :
    Keeps p (assemble rule w s E p).1 ∧
    ∀ u ∈ layout w s E, Signed (assemble rule w s E p).1
      ((assemble rule w s E p).2 u) (stage rule w s E (point u)) := by
  induction s generalizing E p with
  | tip b =>
    rw [assemble]
    refine ⟨keep_batch _ _ _,batch_spec base _ _ _ ?_⟩
    intro u
    rw [stage]
    exact tip_spec rule w base b E u
  | fork b ls l r il ir =>
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    let left := assemble rule w l U p
    let right := assemble rule w r W left.1
    obtain ⟨kl,hl⟩ := il U p base
    obtain ⟨kr,hr⟩ := ir W left.1 (base.trans kl)
    have keep : Keeps p right.1 := kl.trans kr
    rw [assemble]
    refine ⟨keep.trans (keep_batch _ _ _),batch_spec (base.trans keep) _ _ _ ?_⟩
    intro u
    rw [stage,as_rows rule w l U,as_rows rule w r W]
    exact fork_spec rule w b l.root r.root (layout w l U) (layout w r W) left.2 right.2
      (fun x => stage rule w l U (point x)) (fun y => stage rule w r W (point y))
      (fun x hx => (hl x hx).keep kr) hr u

end Schedule

variable (P : Poset) (v : Weight (Fin P.code.N))
    (d : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N))

def job : Job :=
  let C := coversB P.code.rel
  let s := selected P
  let b := assemble (fixes d) v s C []
  (P.code.N,b.1,(layout v s C).map fun r =>
    (addr b.1 (b.2 r).1,decide (r.2 = (baseline P v : ℤ) ∧ outside C d)))

theorem job_reads :
    Reads (job P v d).2.1 (job P v d).2.2
      (optimal (fixes d) v (selected P) (coversB P.code.rel))
      (fun r => atLevel (coversB P.code.rel) d (baseline P v) r.1 r.2) := by
  let C := coversB P.code.rel
  let s := selected P
  let b := assemble (fixes d) v s C []
  let wire := fun z : Row × ℤ =>
    (addr b.1 (b.2 z.1).1,decide (z.1.2 = (baseline P v : ℤ) ∧ outside C d))
  rw [as_rows]
  refine ⟨wire,?_,?_⟩
  · rw [List.map_map]
    rfl
  · intro z hz
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp hz
    have h := (assemble_spec (fixes d) v s C [] (Keeps.refl [])).2 r m
    exact ⟨h.1.2,by simp [wire,atLevel,C]⟩

/-- A concrete plan and root flags for every decision list, including
contradictions and decisions on noncovers. -/
theorem job_count :
    value (finish P.code.N (job P v d).2.1 (job P v d).2.2) =
      (PrefixRank.fiber SignedDecisions.bit (SignedDecisions.winners v P.code.rel) d).card :=
  (separator P v d (job_reads P v d)).trans (counter_eq P v d)

def make (bits : Word) : Job := job P v ((pairs P.code.N).zip bits).reverse

theorem supplies : Supplies P v (make P v) :=
  fun bits _ => ⟨rfl,job_reads P v ((pairs P.code.N).zip bits).reverse⟩

theorem indices :
    let n := P.code.N
    let bits := fun S : SignedDecisions.Selection (Fin n) =>
      (pairs n).map fun e => SignedDecisions.bit e S
    let rank := fun S => (walk n (make P v) false (bits S)).2
    let recover := fun i => (walk n (make P v) true i).1
    let total := counter P v []
    let win := SignedDecisions.winners v P.code.rel
    (∀ S ∈ win, value (rank S) < total ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < total → ∃ S ∈ win, value (rank S) = value i ∧ recover i = bits S :=
  inverse P v (make P v) (supplies P v)

end
end HasseJump.CountProgram.Builder
