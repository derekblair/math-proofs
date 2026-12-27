import MathProofs.HasseJump.CountGuard

/-! # One template for every prefix of the ordered pairs

Only a tip inspects the decisions on its routed arcs. Forks start with
no arcs, so all their products and the negation lines are unconditional.
-/

namespace HasseJump.CountProgram.Guarded
open Builder Sheets SignedBags Frontier.Schedule HasseTreedepth Param
open Binary (Word pairs value)

abbrev Template := ℕ × Mask × Program × Flags

def screen (ok : Bool) (flags : Flags) : Flags :=
  flags.map fun e => (e.1,e.2 && ok)

def instantiate (t : Template) (bits : Word) : Job :=
  (t.1,strip bits t.2.2.1,screen (allows bits t.2.1) t.2.2.2)

def count (t : Template) (bits : Word) := reply (instantiate t bits)

def index (t : Template) := walk t.1 (instantiate t)

open scoped Classical
noncomputable section

section Schedule
variable {V : Type} [DecidableEq V] [Fintype V] (keys : List (V × V)) (w : Weight V)

def tip (b : List V) (E : Arcs V) (r : Row) : RowLine :=
  (orders b).flatMap fun a =>
    let f := rank a
    let T := tied E f
    if Legal (fun _ _ => True) E f then
      mark (localMask keys E f) (selectTerm (1,0) (1,0) r
        (stateOf T b f,SignedDecisions.score w T) (charge a * polarity (cardRel T)))
    else []

theorem resolve_tip (bits : Word) (b : List V) (E : Arcs V) (r : Row) :
    resolve bits (tip keys w b E r) = tipLine (fixes (keys.zip bits).reverse) w b E r := by
  unfold tip tipLine seed
  apply resolve_flat
  intro a
  by_cases h : Legal (fun _ _ => True) E (rank a)
  · simp only [allows_local keys E bits,h,ite_true,true_and,resolve_mark]
    cases allows bits (localMask keys E (rank a)) <;> simp
  · simp [allows_local keys E bits,h,resolve]

private theorem resolve_fork (bits : Word) (rule : Rule V) (b c e : List V)
    (xs ys : List Row) (i j : Row → Names) (r : Row) :
    resolve bits (mark [] (forkLine (fun _ _ => True) w b c e xs ys i j r)) =
      forkLine rule w b c e xs ys i j r := by
  rw [resolve_mark,allows_empty,Bool.cond_true]
  have same (f : V → ℕ) :
      Legal (fun _ _ => True) noArcs f ↔ Legal rule noArcs f := by
    simp [Legal,Checks,noArcs]
  simp only [forkLine,seed,same]

variable (rows : Layout V)

def buildRows : Frontier.Schedule V → Arcs V → Program → Block Row
  | .tip b, E, p => emit p (tip keys w b E) (rows (.tip b) E)
  | .fork b ls l r, E, p =>
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    let left := buildRows l U p
    let right := buildRows r W left.1
    emit right.1 (fun u => mark [] (forkLine (fun _ _ => True) w b l.root r.root
      (rows l U) (rows r W) left.2 right.2 u)) (rows (.fork b ls l r) E)

/-- Filtering after compilation gives exactly the program and names of
fresh compilation. The induction allows an arbitrary earlier program. -/
theorem read_buildRows (bits : Word) (s : Frontier.Schedule V) (E : Arcs V) (p : Program) :
    readBlock bits (buildRows keys w rows s E p) =
      assembleFor (fixes (keys.zip bits).reverse) w rows s E (strip bits p) := by
  induction s generalizing E p with
  | tip b =>
    rw [buildRows,assembleFor]
    exact read_emit bits p _ _ _ (resolve_tip keys w bits b E)
  | fork b ls l r il ir =>
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    let left := buildRows keys w rows l U p
    let right := buildRows keys w rows r W left.1
    have hl : (strip bits left.1,left.2) =
        assembleFor (fixes (keys.zip bits).reverse) w rows l U (strip bits p) := il U p
    have hr : (strip bits right.1,right.2) =
        assembleFor (fixes (keys.zip bits).reverse) w rows r W (strip bits left.1) := ir W left.1
    simp only [buildRows,assembleFor]
    rw [← hl,← hr]
    exact read_emit bits right.1 _ _ _
      (resolve_fork w bits (fixes (keys.zip bits).reverse) b l.root r.root
        (rows l U) (rows r W) left.2 right.2)

def build (s : Frontier.Schedule V) (E : Arcs V) (p : Program) :=
  buildRows keys w (layout w) s E p

theorem read_build (bits : Word) (s : Frontier.Schedule V) (E : Arcs V) (p : Program) :
    readBlock bits (build keys w s E p) =
      assemble (fixes (keys.zip bits).reverse) w s E (strip bits p) :=
  read_buildRows keys w (layout w) bits s E p

end Schedule

variable (P : Poset) (v : Weight (Fin P.code.N))

def prepare : Template :=
  let C := coversB P.code.rel
  let s := selected P
  let keys := pairs P.code.N
  let b := build keys v s C []
  (P.code.N,rootMask keys C,b.1,(layout v s C).map fun r =>
    (b.1.length+1-(b.2 r).1,decide (r.2 = (baseline P v : ℤ))))

theorem specialize_prepare (bits : Word) :
    instantiate (prepare P v) bits = make P v bits := by
  have eq := read_build (pairs P.code.N) v bits (selected P) (coversB P.code.rel) []
  rw [show strip bits [] = [] from rfl] at eq
  simp only [instantiate,prepare,make,job]
  rw [← eq]
  simp only [readBlock,screen,List.map_map,Function.comp_def,addr,strip,List.length_map]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply congrArg (fun f : Row → ℕ × Bool => (layout v (selected P) (coversB P.code.rel)).map f)
  funext r
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.and_eq_true,decide_eq_true_eq,allows_root]

theorem supplies_template : Supplies P v (instantiate (prepare P v)) := by
  rw [show instantiate (prepare P v) = make P v from funext (specialize_prepare P v)]
  exact supplies P v

theorem count_eq (bits : Word) (h : bits.length ≤ P.code.N * P.code.N) :
    value (count (prepare P v) bits) =
      (PrefixRank.fiber SignedDecisions.bit (SignedDecisions.winners v P.code.rel)
        ((pairs P.code.N).zip bits).reverse).card := by
  rw [← Sheets.counter_eq]
  exact answers P v _ (supplies_template P v) bits
    (by simpa only [pairs,List.length_product,List.length_finRange] using h)

theorem index_spec :
    let n := P.code.N
    let bits := fun S : SignedDecisions.Selection (Fin n) =>
      (pairs n).map fun e => SignedDecisions.bit e S
    let rank := fun S => (index (prepare P v) false (bits S)).2
    let recover := fun i => (index (prepare P v) true i).1
    let total := counter P v []
    let win := SignedDecisions.winners v P.code.rel
    (∀ S ∈ win, value (rank S) < total ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < total → ∃ S ∈ win, value (rank S) = value i ∧ recover i = bits S :=
  inverse P v _ (supplies_template P v)

end
end HasseJump.CountProgram.Guarded
