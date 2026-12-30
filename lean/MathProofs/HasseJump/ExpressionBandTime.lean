import MathProofs.HasseJump.ExpressionBandQueries

/-! # Costs of the direct queries

The sweep is polynomial in the input size. Only evaluation needs a
palette allowance, for the discovered palette or two additional colours.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param
open Slots.Syntax hiding palette
open Binary (Word)
noncomputable section

def work (b : ℕ) := Compiler.allowance (b+2) + Compiler.allowance (b+2+2)

def budget (p : Poset) := p.code.N + work (band p)

def requested {A : Type} [Code A] (q : Poset × A) := budget q.1 + csize q.2

private theorem start {A : Type} [Code A] (M : CostModel) {s : A → ℕ}
    (size : PolyIn (fun a : A => csize a) s) : Within M s (fun a => a) := by
  obtain ⟨u,copy,pu⟩ := (PTS.ident (M := M) (α := A)).1
  exact ⟨⟨u,copy,PolyIn.comp (f := id) pu size⟩,size⟩

private theorem order_size : PolyIn (fun p : Poset => csize p) budget :=
  PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets
    (PolyIn.self.mono fun _ => Nat.le_add_right _ _)

private theorem extra : PolyIn (fun p => Compiler.allowance (palette p+2)) budget := by
  refine PolyIn.self.mono fun p => ?_
  exact (Nat.le_add_left _ (Compiler.allowance (palette p))).trans
    (Nat.le_add_left (work (band p)) p.code.N)

theorem report_time (M : CostModel) :
    Within M budget report ∧ Within M budget firstList := by
  have input := start M order_size
  have tape := input.post pts_discover
  have anon := tape.post Orientation.pts_erase
  have req := (input.post pts_posetCode).pair (tape.pair (input.post (PTS.const ([] : Word))))
  have base : PolyIn (fun p => Compiler.allowance (palette p)) budget := by
    refine PolyIn.self.mono fun p => ?_
    exact (Nat.le_add_right _ (Compiler.allowance (palette p+2))).trans
      (Nat.le_add_left (work (band p)) p.code.N)
  exact ⟨anon.comp Compiler.evaluate_time (anon.2.add base),
    req.comp (Compiler.indexing_time (M := M)).2.2 (req.2.add extra)⟩

section
variable {A : Type} [Code A]

private theorem request_size : PolyIn (fun q : Poset × A => csize q) requested := by
  have left : PolyIn (fun q : Poset × A => budget q.1) requested :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have right : PolyIn (fun q : Poset × A => csize q.2) requested :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact ((PolyIn.comp (f := Prod.fst) order_size left).add right).add (PolyIn.const 1)

private theorem extra_query :
    PolyIn (fun q : Poset × A => Compiler.allowance (palette q.1+2)) requested := by
  have left : PolyIn (fun q : Poset × A => budget q.1) requested :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have base := extra
  generalize palette = k at base ⊢
  exact PolyIn.comp (f := Prod.fst) base left

private theorem packed (M : CostModel) :
    Within M requested (fun q : Poset × A => (discover q.1,q.2)) := by
  have input := start M (request_size (A := A))
  exact (input.post (PTS.fst.comp pts_discover)).pair (input.post PTS.snd)

end

theorem indexing_time (M : CostModel) :
    Within M requested conditioned ∧ Within M requested indexWalk ∧
      Within M requested vertices := by
  obtain ⟨bins,seek,out⟩ := Compiler.indexing_time (M := M)
  have a := packed (A := Word) M
  have b := packed (A := Column × Bool × Word) M
  have c := ((start M (request_size (A := Word))).post (PTS.fst.comp pts_posetCode)).pair a
  exact ⟨a.comp bins (a.2.add extra_query),b.comp seek (b.2.add extra_query),
    c.comp out (c.2.add extra_query)⟩

def byBand : Parameterized where
  I := Poset
  size := fun p => p.code.N
  param := band

theorem fpt {M : CostModel} {B : Type} [Code B] {f : Poset → B} (h : Within M budget f) :
    ∃ t, M.Runs f t ∧ FPTBound byBand (fun p => t p + csize (f p)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := h
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,run,fun r => C * (work r+1)^e,e,?_⟩
  change ∀ p : Poset, t p + csize (f p) ≤ C * (work (band p)+1)^e * (p.code.N+1)^e
  intro p
  have cap : budget p + 1 ≤ (work (band p)+1) * (p.code.N+1) := by
    rw [budget,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.mul_assoc,← mul_pow]
  exact (le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))

end
end HasseJump.Clique.Search.Band
