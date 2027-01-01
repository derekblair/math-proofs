import MathProofs.Erdos151.RamseyWalkSquare

/-! Five triples at 126 edges allow at most 44 incidences.
One block leaves at most four doubles outside. In two blocks
either every double fits or one of the blocks spans a square. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem together (p : Five A L) (k : K.card = 3) (eq : block L K = triples L) :
    (∑ x, (L x).card) ≤ 44 := by
  have all (y) (i : y ∈ outside L K) : Miss A L y := by
    obtain ⟨n,z,d⟩ := p.off i
    rw [eq,mem_triple] at n
    rw [eq] at z
    have := p.rows.degree y
    have := p.floor y
    exact ⟨by omega,z⟩
  have few : (outside L K).card ≤ 4 := by
    by_contra! many
    obtain ⟨C,inc,five⟩ := exists_subset_card_eq (show 5 ≤ (outside L K).card by omega)
    have t := p.missed_cost (C := C) fun y i => all y (inc i)
    have cap := LowPairs.mass_bound p.rows.thin.tf C
    rw [five] at cap t
    have := five_low_mass p.rows.thin p.size (fun _ j => (mem_sixes.mp (p.sub j)).le)
    have := p.budget
    have bound : (sixes A).card ≤ 6 := p.distribution.elim (fun n => by omega) (fun b => b.six.le)
    omega
  have bound := p.one k
  rw [sum_congr (s₁ := outside L K) rfl (fun y i => (all y i).1),
    sum_const,smul_eq_mul] at bound
  omega

theorem separated (p : Five A L) {a b : Point} (i : a ∈ triples L) (j : b ∈ triples L)
    (out : b ∉ block L (L a)) : (∑ x, (L x).card) ≤ 44 := by
  have k := mem_triple.mp i
  have l := mem_triple.mp j
  have cover := p.two i j out
  by_cases fit : SideCover L (L a) (L b)
  · exact fit.bound p.rows k l
  have bad : ∃ y, y ∈ outside L (L a) ∧ y ∈ outside L (L b) := by
    unfold SideCover at fit
    push Not at fit
    obtain ⟨y,u,v⟩ := fit
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,u⟩,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  obtain ⟨y,u,v⟩ := bad
  obtain ⟨ua,za,d⟩ := p.off u
  obtain ⟨ub,zb,_⟩ := p.off v
  have sep := block_disjoint out
  have miss : Miss A L y := by
    have ne : y ∉ triples L := by rw [← cover]; exact fun m => (mem_union.mp m).elim ua ub
    rw [mem_triple] at ne
    have := p.rows.degree y
    have := p.floor y
    have t := links_split (G := A) (U := {y}) sep
    rw [cover] at t
    simp only [links,sum_singleton] at t
    exact ⟨by omega,by omega⟩
  have := p.four_edges miss
  have sz := card_union_of_disjoint sep
  rw [cover,p.size] at sz
  have := card_pos.mpr (show (block L (L a)).Nonempty from ⟨a,self_block L a⟩)
  have := card_pos.mpr (show (block L (L b)).Nonempty from ⟨b,self_block L b⟩)
  have := small_block p.rows (block_sub (L := L) k) (by omega) (by omega)
  have := small_block p.rows (block_sub (L := L) l) (by omega) (by omega)
  have split := block_split p.rows k (triples L) (Subset.refl _) (block_sub k)
  have rest : triples L \ block L (L a) = block L (L b) := by
    rw [← cover]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun u => u.1.resolve_left u.2,fun m => ⟨.inr m,fun n => disjoint_left.mp sep n m⟩⟩
  rw [rest] at split
  by_cases four : (block L (L a)).card = 4
  · exact p.square k four (by omega)
  exact p.square l (by omega) (by omega)

theorem bound (p : Five A L) : (∑ x, (L x).card) ≤ 44 := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size]; decide)
  have k := mem_triple.mp i
  by_cases all : triples L ⊆ block L (L a)
  · exact p.together k (Subset.antisymm (block_sub k) all)
  obtain ⟨b,j,out⟩ := not_subset.mp all
  exact p.separated i j out

end Erdos151.MarkSums.WalkDeficit.Five
