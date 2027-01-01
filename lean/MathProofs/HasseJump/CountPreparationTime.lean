import MathProofs.HasseJump.CountTargetCost
import MathProofs.HasseJump.CountEmissionCost
import MathProofs.HasseJump.CountEmissionSpec

/-! # Signed queries from the original order and binary weights

Compose the polynomial emitter with the automatic numerical search.
The size of the intermediate catalog comes from the padded size proof,
independently of the running-time laws of the cost model.
-/

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param
open Frontier.Transfer.Traversal
open Binary (Word pairs value)

variable {M : CostModel} {A B : Type} [Code A] [Code B]

def padded (p : Poset) (w : Weights) : WithSpace :=
  ⟨(selectInput p (clipped p.code.N w),Q (universeIndex (guess p.code))),le_rfl⟩

theorem padded_size {P : A → Poset} {W : A → Weights} {D : A → ℕ}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) :
    PolyIn (fun x => csize (padded (P x) (W x)))
      (fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x) := by
  let scale := fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x
  have self : PolyIn scale scale := PolyIn.self
  have d : PolyIn D scale := self.mono fun _ => Nat.le_add_left _ _
  have data := PolyIn.comp (f := fun x : A => x) size d
  have order := PolyIn.comp (f := fun x : A => x) p.2 data
  have m := ((p.comp (pts_posetCode.comp pts_N)).pair w).comp pts_clipped
  have weights := PolyIn.comp (f := fun x : A => x) m.2 data
  refine ((((order.add self).add weights).add self).add (PolyIn.const 5)).mono fun x => ?_
  change csize (((P x),guess (P x).code,clipped (P x).code.N (W x)),
    Q (universeIndex (guess (P x).code))) ≤ _
  obtain ⟨room,_,index⟩ := guess_budget (P x)
  simp only [csize_prod,csize_nat,scale]
  omega

private theorem generator_size {P : A → Poset} {W : A → Weights} {D : A → ℕ}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) :
    PolyIn (fun x => csize (generate (P x) (W x)))
      (fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x) := by
  have small := padded_size p w size
  exact PolyIn.comp (f := fun x => padded (P x) (W x)) (pts_accepted (M := M)).2 small

private theorem pipeline {P : A → Poset} {W : A → Weights} {D : A → ℕ}
    {post : A × Guarded.Template → B}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) (last : PTS M post) :
    ∃ (t : A → ℕ) (C e : ℕ),
      M.Runs (fun x => post (x,template (P x) (W x))) t ∧
      ∀ x, t x ≤ C * (Guarded.factor (P x) * (D x + 1))^e := by
  have n := p.comp (pts_posetCode.comp pts_N)
  have raw := (n.pair w).comp pts_clipped
  have step : PTS M fun q : A × Catalog =>
      post (q.1,compile (P q.1).code.N (W q.1) q.2) :=
    (PTS.fst.pair (((pts_up n).pair ((pts_up w).pair PTS.snd)).comp pts_compile)).comp last
  let scale := fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x
  have self : PolyIn scale scale := PolyIn.self
  have d : PolyIn D scale := self.mono fun _ => Nat.le_add_left _ _
  have data := PolyIn.comp (f := fun x : A => x) size d
  have cat := generator_size p w size
  let input := fun x => (x,generate (P x) (W x))
  have packed : PolyIn (fun x => csize (input x)) scale := (data.add cat).add (PolyIn.const 1)
  obtain ⟨ti,ri⟩ := M.ident (α := A)
  obtain ⟨_,gen,cost⟩ := accepted_poly (accepted_time M) p raw size
  obtain ⟨_,execute,poly⟩ := step.1
  have run := M.comp (M.pair ri gen) execute
  have total : ∃ t, M.Runs (fun x => post (x,template (P x) (W x))) t ∧
      PolyIn t (fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x) :=
    ⟨_,run,
      ((PolyIn.const ti).add cost).add (PolyIn.comp (f := input) poly packed)⟩
  obtain ⟨t,C,e,run,h⟩ := product_time total
  refine ⟨t,C,e,run,fun x => (h x).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (width_factor (treewidth (HasseAdj (P x).code.rel)))) _)

theorem template_time (M : CostModel) :
    ∃ (t : Source → ℕ) (C e : ℕ), M.Runs (fun x : Source => template x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1 * (extent x + 1))^e :=
  pipeline (P := Prod.fst) (W := Prod.snd) (post := Prod.snd) PTS.fst PTS.snd input_size PTS.snd

private theorem argument_size :
    PolyIn (fun x : Source × A => csize x) (fun x => extent x.1 + csize x.2) := by
  let d := fun x : Source × A => extent x.1 + csize x.2
  have self : PolyIn d d := PolyIn.self
  have first : PolyIn (fun x : Source × A => extent x.1) d :=
    self.mono fun _ => Nat.le_add_right _ _
  have second : PolyIn (fun x : Source × A => csize x.2) d :=
    self.mono fun _ => Nat.le_add_left _ _
  exact ((PolyIn.comp (f := Prod.fst) input_size first).add second).add (PolyIn.const 1)

/-- Charge the written order, numerical template and extra arguments
even in a cost model without a general bound on the size of a result. -/
theorem prepared_size (M : CostModel) :
    PolyIn (fun x : Source × A => csize ((x.1.1.code,template x.1.1 x.1.2),x.2))
      (fun x => Q (universeIndex (treewidth (HasseAdj x.1.1.code.rel))) +
        (extent x.1 + csize x.2)) := by
  let scale := fun x : Source × A => Q (universeIndex (treewidth (HasseAdj x.1.1.code.rel))) +
    (extent x.1 + csize x.2)
  have self : PolyIn scale scale := PolyIn.self
  have d : PolyIn (fun x : Source × A => extent x.1 + csize x.2) scale :=
    self.mono fun _ => Nat.le_add_left _ _
  have data := PolyIn.comp (f := fun x : Source × A => x) argument_size d
  have p : PTS M fun x : Source × A => x.1.1 := PTS.fst.fst'
  have w : PTS M fun x : Source × A => x.1.2 := PTS.fst.snd'
  have cat := generator_size p w argument_size
  let input := fun x : Source × A => (x,generate x.1.1 x.1.2)
  have small : PolyIn (fun x => csize (input x)) scale := (data.add cat).add (PolyIn.const 1)
  have order := p.comp pts_posetCode
  have emit : PTS M fun z : (Source × A) × Catalog =>
      ((z.1.1.1.code,compile z.1.1.1.code.N z.1.1.2 z.2),z.1.2) :=
    ((pts_up order).pair (((pts_up (order.comp pts_N)).pair
      ((pts_up w).pair PTS.snd)).comp pts_compile)).pair PTS.fst.snd'
  exact PolyIn.comp (f := input) emit.2 small

/-- One shared template even when the postprocessor makes several
different queries. The postprocessor also has the source order. -/
theorem post_time {f : (PosetCode × Guarded.Template) × A → B} (h : PTS M f) :
    ∃ (t : Source × A → ℕ) (C e : ℕ),
      M.Runs (fun x : Source × A => f ((x.1.1.code,template x.1.1 x.1.2),x.2)) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1 * (extent x.1 + csize x.2 + 1))^e :=
  pipeline (P := fun x : Source × A => x.1.1) (W := fun x => x.1.2)
    (post := fun q => f ((q.1.1.1.code,q.2),q.1.2)) PTS.fst.fst' PTS.fst.snd'
    argument_size ((((PTS.fst.fst'.fst'.comp pts_posetCode).pair PTS.snd).pair
      PTS.fst.snd').comp h)

def prefixCount (src : Source) (bits : Word) :=
  Guarded.count (template src.1 src.2) bits

def indexed (src : Source) (arg : Bool × Word) :=
  Guarded.index (template src.1 src.2) arg.1 arg.2

theorem prefix_time (M : CostModel) :
    ∃ (t : Source × Word → ℕ) (C e : ℕ),
      M.Runs (fun x : Source × Word => prefixCount x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1 * (extent x.1 + csize x.2 + 1))^e :=
  pipeline (P := fun x : Source × Word => x.1.1) (W := fun x => x.1.2)
    (post := fun q => Guarded.count q.2 q.1.2) PTS.fst.fst' PTS.fst.snd' argument_size
    ((PTS.snd.pair PTS.fst.snd').comp Guarded.pts_count)

theorem indexed_time (M : CostModel) :
    ∃ (t : Source × Bool × Word → ℕ) (C e : ℕ),
      M.Runs (fun x : Source × Bool × Word => indexed x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1 * (extent x.1 + csize x.2 + 1))^e :=
  pipeline (P := fun x : Source × Bool × Word => x.1.1) (W := fun x => x.1.2)
    (post := fun q => Guarded.index q.2 q.1.2.1 q.1.2.2) PTS.fst.fst' PTS.fst.snd'
    argument_size ((PTS.snd.pair PTS.fst.snd').comp Guarded.pts_index)

theorem indexed_spec (P : Poset) (w : Weights) :
    let n := P.code.N
    let v := signed n w
    let bits := fun S : SignedDecisions.Selection (Fin n) =>
      (pairs n).map fun e => SignedDecisions.bit e S
    let rank := fun S => (indexed (P,w) (false,bits S)).2
    let recover := fun i => (indexed (P,w) (true,i)).1
    let win := SignedDecisions.winners v P.code.rel
    (∀ S ∈ win, value (rank S) < win.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < win.card → ∃ S ∈ win, value (rank S) = value i ∧ recover i = bits S := by
  let v := signed P.code.N w
  have total : Sheets.counter P v [] = (SignedDecisions.winners v P.code.rel).card := by
    rw [Sheets.counter_eq,PrefixRank.fiber_nil]
  have inverse := Guarded.index_spec P v
  dsimp only at inverse
  rw [total] at inverse
  simp only [indexed,template_eq]
  exact inverse

end HasseJump.CountProgram.Targets
