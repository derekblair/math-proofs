import MathProofs.Erdos151.RamseyCopyScores96
import MathProofs.Erdos151.RamseyHigh96
import MathProofs.Erdos151.RamseyRegular119

/-! A spanning copy of the reference is impossible at a high cut.
This gives a necessary exclusion test on the four outstanding branches. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open Reference

variable {X : Index → Finset Index} {E : Table} {p : Index ≃ Index}

private theorem transfer (r : ResidualGraph 130 130 X) (rep : Represents X E p)
    {A S : Finset Index} (same : ∀ w, w ∈ A ↔ p w ∈ S) (v : Index) :
    (Reference.links E A v).card = (neighborsIn r.graph S (p v)).card ∧
    total E A v = rowsum r.graph S (p v) := by
  have eq (u) : (Reference.links E A u).map p.toEmbedding = neighborsIn r.graph S (p u) := by
    ext z
    obtain ⟨w,rfl⟩ := p.surjective z
    rw [mem_map_equiv,Equiv.symm_apply_apply,Reference.links,mem_filter,mem_neighbors,same,rep]
    rfl
  have size (u) : (Reference.links E A u).card = (neighborsIn r.graph S (p u)).card := by
    rw [← eq u,card_map]
  refine ⟨size v,?_⟩
  rw [total,rowsum,← eq v,sum_map]
  exact sum_congr rfl fun w _ => size w

theorem no_high_copy (r : ResidualGraph 130 130 X) {x : Index}
    (degree : (neighborsIn r.graph univ x).card = 8)
    (cut : mass r.graph (dual r.graph univ x) = 136)
    (high : High r.graph (dual r.graph univ x)) : ¬ Contains34 X := by
  intro copy
  have size : mass r.graph univ = 260 := by
    rw [r.mass_eq]
    exact le_antisymm r.upper r.lower
  have rs : rowsum r.graph univ x = 62 := by
    have := r.thin34.mass_split (mem_univ x)
    omega
  have wide : ResidualGraph 117 130 X :=
    ⟨r.loopless,r.edge,le_trans (by decide : 2*117 ≤ 2*130) r.lower,r.upper,r.cap⟩
  obtain ⟨t,i,p,rep⟩ := covers34 wide copy
  obtain ⟨u,rfl⟩ := p.surjective x
  obtain ⟨d,s⟩ := transfer r rep (A := univ) (S := univ) (fun _ => by simp) u
  obtain ⟨v,j,large⟩ := Reference.low t i u (d.trans degree) (s.trans rs)
  have same (w) : w ∈ rest (variant34 t) u ↔ p w ∈ dual r.graph univ (p u) := by
    rw [rest,mem_filter,mem_dual,rep]
    simp only [mem_univ,true_and,ne_eq,Equiv.apply_eq_iff_eq]
    rfl
  obtain ⟨dv,sv⟩ := transfer r rep same v
  dsimp only at large
  rw [dv,sv] at large
  exact (Nat.not_lt_of_ge (high.quota _ ((same v).mp j))) large

end Erdos151.Window96
