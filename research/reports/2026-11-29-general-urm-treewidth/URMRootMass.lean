import URMEndpointOrders
import URMBatchCount

namespace URMForestLift.Reduction.Graph
open URMTreewidth Finset URMUnrank
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {t : ℕ} {td : NiceTD V}

/-- One position per endpoint weak order. Forest witnesses are
existential inside the test, so changing ties cannot multiply a cell. -/
def cells (td : NiceTD V) (M : Finset (Sym2 V)) :=
  univ.filter fun ν : WeakOrder (satVerts M) =>
    Agrees M (ranks ν) ∧ ∀ c ∈ nodes td, Full M (ranks ν) c

theorem expand_mem (h : td.RootValid G t) (hm : IsMatching G M) (ω : WeakOrder M) :
    expandOrder hm ω ∈ cells td M ↔ IsValidPeelingOrder G M ω := by
  simp only [cells,mem_filter,mem_univ,true_and,expand_ranks]
  exact (and_iff_right (peel_agrees hm ω)).trans (full_iff h hm (peel_agrees hm ω))

def cellMass (td : NiceTD V) (M : Finset (Sym2 V)) :=
  ∑ ν ∈ cells td M, (-1 : ℤ)^(M.card + ν.numLevels.val)

theorem mass_peel (h : td.RootValid G t) (hm : IsMatching G M) :
    cellMass td M = peelSum G M := by
  unfold cellMass peelSum
  rw [← sum_filter]
  symm
  refine sum_bij (fun ω _ => expandOrder hm ω) ?_ ?_ ?_ ?_
  · intro ω hω
    exact (expand_mem h hm ω).mpr (mem_filter.mp hω).2
  · intro ω _ ν _ eq
    exact expand_injective hm eq
  · intro ν hν
    obtain ⟨ω,rfl⟩ := expand_onto hm ν (mem_filter.mp hν).2.1
    exact ⟨ω,mem_filter.mpr ⟨mem_univ _,(expand_mem h hm ω).mp hν⟩,rfl⟩
  · intro ω _
    have le : ω.numLevels.val ≤ M.card := by
      simpa using Nat.le_of_lt_succ ω.numLevels.isLt
    exact neg_one_pow_sub le

theorem cell_indicator (h : td.RootValid G t) (hm : IsMatching G M) :
    cellMass td M = if IsUniquelyRestricted G M then 1 else 0 :=
  (mass_peel h hm).trans (signedPeel_urm_indicator G M)

theorem cell_batches (h : td.RootValid G t) (hm : IsMatching G M) :
    cellMass td M = Batches.total G M.card M :=
  (cell_indicator h hm).trans (Batches.cancellation hm M.card le_rfl).symm

/-- Existence, independently of the signed mass and including the
empty graph. Any accepted order gives an actual rank certificate. -/
theorem cells_nonempty (h : td.RootValid G t) (hm : IsMatching G M) :
    (cells td M).Nonempty ↔ IsUniquelyRestricted G M := by
  constructor
  · rintro ⟨ν,hν⟩
    obtain ⟨eq,good⟩ := (mem_filter.mp hν).2
    exact isUniquelyRestricted_of_rankCert ((full_iff h hm eq).mp good)
  · intro hu
    by_contra empty
    have zero : cellMass td M = 0 := by
      simp [cellMass,not_nonempty_iff_eq_empty.mp empty]
    rw [cell_indicator h hm,if_pos hu] at zero
    exact one_ne_zero zero

def conditioned (td : NiceTD V) (G : SimpleGraph V) (P : Finset (Sym2 V) → Prop)
    (R A : Finset (Sym2 V)) :=
  (∑ M ∈ fiber (univ.filter fun M => IsMatching G M ∧ P M) R A, cellMass td M).toNat

theorem conditioned_eq (h : td.RootValid G t) (P : Finset (Sym2 V) → Prop) :
    conditioned td G P = Batches.count G P := by
  funext R A
  unfold conditioned Batches.count
  apply congrArg Int.toNat
  refine sum_congr rfl fun M hm => cell_batches h ?_
  exact (mem_filter.mp (mem_filter.mp hm).1).2.1

theorem conditioned_card (h : td.RootValid G t) (P : Finset (Sym2 V) → Prop)
    (R A : Finset (Sym2 V)) :
    conditioned td G P R A = (fiber (Batches.target G P) R A).card := by
  rw [conditioned_eq h,Batches.count_eq]

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.expand_mem
#print axioms URMForestLift.Reduction.Graph.mass_peel
#print axioms URMForestLift.Reduction.Graph.cell_indicator
#print axioms URMForestLift.Reduction.Graph.cell_batches
#print axioms URMForestLift.Reduction.Graph.cells_nonempty
#print axioms URMForestLift.Reduction.Graph.conditioned_eq
#print axioms URMForestLift.Reduction.Graph.conditioned_card
