import MathProofs.PrototypeMotifs.Bits

/-! The input is only the shore-labelled simple graph. The fixed
parameters, pattern and counting mode are separate arguments. -/
namespace PrototypeMotifs
open Finset
noncomputable section
namespace Host
variable {V : Type} [Fintype V] (G : Host V)

/-- Each edge is counted once, from its false endpoint. -/
def edges := ∑ x ∈ G.shore false, (G.adj x).card

theorem volume_eq : G.volume = 2*G.edges := by
  classical
  have e (x y : V) : (y ∈ G.adj x ∧ G.side x = true) ↔
      (x ∈ G.adj y ∧ G.side y = false) := by
    constructor
    · rintro ⟨a,h⟩
      exact ⟨G.rev a,by have := G.cross a; cases t : G.side y <;> simp_all⟩
    · rintro ⟨a,h⟩
      exact ⟨G.rev a,by have := G.cross a; cases t : G.side x <;> simp_all⟩
  have f (b : Bool) : ∑ x ∈ G.shore b, (G.adj x).card =
      ∑ x, ∑ y, if y ∈ G.adj x ∧ G.side x = b then 1 else 0 := by
    rw [shore,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases a : G.side x = b <;> simp [a]
  have q : ∑ x ∈ G.shore true, (G.adj x).card = G.edges := by
    rw [edges,f,f,sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (e x y) rfl rfl
  rw [two_mul,← show (∑ x ∈ G.shore true, (G.adj x).card) + G.edges = G.edges + G.edges by rw [q],
    edges,shore,shore,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases G.side x <;> simp

variable [LinearOrder V] {k r w p : ℕ}

structure Certificate (G : Host V) (k r w : ℕ) (P : Pattern p) (ind : Bool) : Prop where
  answer : G.count k r w P ind = copies P G ind
  exact : G.total k r w (G.chooseSide k r w p) P ind =
    (↑(copies P G ind * (autos P).card) : ℤ)
  positive : 0 < (autos P).card
  arithmetic :
    let b := G.chooseSide k r w p
    safeRun (G.fields k r b) (cap k r w) (limit (Fintype.card V) k r w p) (G.query k r b P ind)
  addresses : G.records k r w P ind ≤ limit (Fintype.card V) k r w p
  divisor : (autos P).card ≤ limit (Fintype.card V) k r w p
  width : 2 * limit (Fintype.card V) k r w p < 2 ^ bits (Fintype.card V) k r w p
  time : G.bitWork k r w P ind ≤
    (Fintype.card V + 2*G.edges + 1) * (Nat.log 2 (Fintype.card V)+3)^5 * coeff k r w p

/-- The same deterministic algorithm and the same numerical bound for
both induced and ordinary copies. Either shore can supply the promise. -/
theorem exact_count (h : G.Promise k r w) (P : Pattern p) (ind : Bool) :
    G.Certificate k r w P ind := by
  refine ⟨correct P ind h,?_,aut_pos P,G.safe h P ind,G.index_fits h P ind,
    divisor_fits _ _ _ _ _,fits_word ..,?_⟩
  · rw [trial _ _ (h.passes p),orbit_count]
  · rw [← G.volume_eq]
    exact G.fast h P ind

end Host
end
end PrototypeMotifs
