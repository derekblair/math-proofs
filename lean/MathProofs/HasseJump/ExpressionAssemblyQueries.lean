import MathProofs.HasseJump.ExpressionAssemblyTime

/-! # Whole-order queries after local synthesis

The expanded tape has all names of the original order. The allowance
for the orientation pass and the two extra labels in a slot query is
absorbed by the local search with largest palette.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax
open Binary (Word)
open scoped Classical
noncomputable section

def data (p : Poset) : Orientation.Data :=
  let s := assemble false p
  (p.code,s.1,s.2.2)

theorem data_spec (p : Poset) :
    ∃ t : Term (Fin p.code.N) (Fin (coverWidth p)),
      t.Presents false (und (Covers p.code.rel)) ∧ data p = Orientation.input p t := by
  obtain ⟨t,h,e⟩ := assemble_spec false p
  exact ⟨t,h,by rw [data,e]; rfl⟩

theorem report_spec (p : Poset) :
    let out := Orientation.report (data p)
    out.1.map Binary.value = (List.range (p.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB p.code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber p ∧
    ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ,
      Orientation.firstList (data p) = w.map Fin.val := by
  obtain ⟨t,h,e⟩ := data_spec p
  rw [e]
  have spec := Orientation.report_eq (P := p) h
  exact ⟨spec.1,spec.2,Orientation.first_correct (P := p) h⟩

theorem same_list (p : Poset) (i : Word) :
    Orientation.vertices (data p,i) = Orientation.vertices (prepare p,i) := by
  obtain ⟨t,h,e⟩ := data_spec p
  rw [e]
  exact (presentation_independent p h i).symm

theorem data_time (M : CostModel) : Within M (budget false) data := by
  have f : PTS M fun q : PosetCode × Source => (q.1,q.2.1,q.2.2.2) :=
    PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.snd')
  exact (((input_time M false).post pts_posetCode).pair (assemble_time M false)).post f

theorem extra_time (j : ℕ) (le : j ≤ 2) :
    PolyIn (fun p => Compiler.allowance (4*(data p).2.1+j)) (budget false) := by
  have h : PolyIn (fun p => 2^(coverWidth p * coverWidth p)) (budget false) :=
    PolyIn.self.mono fun p => (power_le false p).trans (Nat.le_add_right _ _)
  have two : PolyIn (fun p => 2^(coverWidth p * coverWidth p+1)) (budget false) :=
    (h.mul (PolyIn.const 2)).mono fun p => (pow_succ 2 _).le
  have poly : PolyIn (fun z : ℕ => z^600) id := PolyBounded.id.pow 600
  have high := PolyIn.comp (f := fun p => 2^(coverWidth p * coverWidth p+1)) poly two
  refine (high.add high).mono fun p => ?_
  obtain ⟨t,_,e⟩ := data_spec p
  rw [e]
  exact allowance_bound (coverWidth p) j le

theorem report_time (M : CostModel) :
    Within M (budget false) (fun p => Orientation.report (data p)) ∧
    Within M (budget false) (fun p => Orientation.firstList (data p)) := by
  have start := data_time M
  exact ⟨start.comp Orientation.report_time (start.2.add (extra_time 0 (by decide))),
    start.comp Orientation.first_time (start.2.add (extra_time 2 le_rfl))⟩

variable {M : CostModel} {A B : Type} [Code A] [Code B]

def QueryCost (M : CostModel) (f : Orientation.Data × A → B) :=
  Within M (fun q : Poset × A => budget false q.1 + csize q.2)
    (fun q => f (data q.1,q.2))

theorem query_time {f : Orientation.Data × A → B}
    (h : Within M (fun q : Orientation.Data × A =>
      csize q + Compiler.allowance (4*q.1.2.1+2)) f) : QueryCost M f := by
  have base := (input_time M false).2
  have prep := data_time M
  have power := extra_time 2 le_rfl
  unfold QueryCost
  generalize budget false = cost, data = g at base prep power ⊢
  let s := fun q : Poset × A => cost q.1 + csize q.2
  have self : PolyIn s s := PolyIn.self
  have left : PolyIn (fun q : Poset × A => cost q.1) s :=
    self.mono fun _ => Nat.le_add_right _ _
  have right : PolyIn (fun q : Poset × A => csize q.2) s :=
    self.mono fun _ => Nat.le_add_left _ _
  have size : PolyIn (fun q : Poset × A => csize q) s :=
    ((PolyIn.comp (f := Prod.fst) base left).add right).add (PolyIn.const 1)
  obtain ⟨u,copy,pu⟩ := (PTS.ident (M := M) (α := Poset × A)).1
  have input : Within M s (fun q : Poset × A => q) :=
    ⟨⟨u,copy,PolyIn.comp (f := id) pu size⟩,size⟩
  have pack := ((input.post PTS.fst).comp prep left).pair (input.post PTS.snd)
  exact pack.comp h (pack.2.add (PolyIn.comp (f := Prod.fst) power left))

theorem indexing_time (M : CostModel) :
    QueryCost M Orientation.conditioned ∧ QueryCost M Orientation.indexWalk ∧
      QueryCost M Orientation.vertices :=
  ⟨query_time Orientation.conditioned_time,query_time Orientation.index_time,
    query_time Orientation.vertices_time⟩

end
end HasseJump.Clique.Search.Parts
