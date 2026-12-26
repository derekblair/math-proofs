import URMOracle
import URMIndex
import MathProofs.URMTreewidth.Mandatory

namespace URMTreewidth.Batches
open Finset URMUnrank
variable {V : Type} [LinearOrder V]

/-- Fix the score and both original masks once. Later branches can only
filter this family. An infeasible original requirement leaves the family empty. -/
def bestMask (td : NiceTD V) (w : Sym2 V → ℤ) (R A : Finset (Sym2 V)) :
    Finset (Sym2 V) → Bool :=
  let k := signedOptimizer (forceWeight w A R) td A
  fun M => decide (R ⊆ M ∧ M ⊆ A ∧ signedWeight (forceWeight w A R) M = k)

def bestCount (td : NiceTD V) (w : Sym2 V → ℤ) (R A : Finset (Sym2 V)) :=
  probeCount td (bestMask td w R A)

variable [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

def Best (G : SimpleGraph V) (w : Sym2 V → ℤ) (R A M : Finset (Sym2 V)) :=
  R ⊆ M ∧ M ⊆ A ∧ ∀ N ⊆ A, IsUniquelyRestricted G N → R ⊆ N →
    signedWeight w N ≤ signedWeight w M

theorem bestMask_iff (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (R A M : Finset (Sym2 V)) (hu : IsUniquelyRestricted G M) :
    bestMask td w R A M = true ↔ Best G w R A M := by
  simp only [bestMask,decide_eq_true_eq,Best]
  constructor
  · rintro ⟨hr,hm,eq⟩
    refine ⟨hr,hm,fun N hn hN req => ?_⟩
    have le := signedWeight_le_optimizer h (forceWeight w A R) hN hn
    exact (forced_comparison w hm hn req (le.trans_eq eq.symm)).2
  · rintro ⟨hr,hm,best⟩
    obtain ⟨N,hn,hN,eq⟩ := signedOptimizer_attained h (forceWeight w A R) A
    have le := signedWeight_le_optimizer h (forceWeight w A R) hu hm
    have req := (forced_comparison w hn hm hr (le.trans_eq eq.symm)).1
    refine ⟨hr,hm,le_antisymm le ?_⟩
    rw [← eq,forceWeight_eq,forceWeight_eq,inter_eq_right.mpr req,inter_eq_right.mpr hr]
    exact add_le_add (best N hn hN req) le_rfl

theorem bestCount_card (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (R A Q D : Finset (Sym2 V)) :
    bestCount td w R A Q D = (fiber (target G (Best G w R A)) Q D).card := by
  have eq : target G (fun M => bestMask td w R A M = true) = target G (Best G w R A) := by
    ext M
    simp only [target,mem_filter,mem_univ,true_and]
    exact and_congr_right (fun hu => bestMask_iff h w R A M hu)
  rw [bestCount,probe_card h,eq]

theorem bestCount_reference (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (R A : Finset (Sym2 V)) : bestCount td w R A = count G (Best G w R A) := by
  funext Q D
  exact (bestCount_card h w R A Q D).trans (count_eq G _ Q D).symm

theorem best_index (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (R A : Finset (Sym2 V)) (es : List (Sym2 V)) (ha : A ⊆ R ∪ es.toFinset)
    (M : Finset (Sym2 V)) (hu : IsUniquelyRestricted G M) (hm : Best G w R A M) :
    indexOf (bestCount td w R A) es R A M < bestCount td w R A R A ∧
      unrank (bestCount td w R A) es R A (indexOf (bestCount td w R A) es R A M) = M := by
  apply indexOf_spec (bestCount_card h w R A) es R A ha
  simp only [fiber,target,mem_filter,mem_univ,true_and]
  exact ⟨⟨hu,hm⟩,hm.1,hm.2.1⟩

theorem best_unrank (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (R A : Finset (Sym2 V)) (es : List (Sym2 V)) (ha : A ⊆ R ∪ es.toFinset)
    (i : ℕ) (hi : i < bestCount td w R A R A) :
    let M := unrank (bestCount td w R A) es R A i
    IsUniquelyRestricted G M ∧ Best G w R A M ∧
      indexOf (bestCount td w R A) es R A M = i := by
  let M := unrank (bestCount td w R A) es R A i
  have mem := (cover (bestCount_card h w R A) es R A ha M).mpr ⟨i,hi,rfl⟩
  simp only [fiber,target,mem_filter,mem_univ,true_and] at mem
  obtain ⟨⟨hu,hm⟩,_⟩ := mem
  exact ⟨hu,hm,indexOf_unrank (bestCount_card h w R A) es R A ha i hi⟩

end URMTreewidth.Batches
#print axioms URMTreewidth.Batches.bestMask_iff
#print axioms URMTreewidth.Batches.bestCount_card
#print axioms URMTreewidth.Batches.bestCount_reference
#print axioms URMTreewidth.Batches.best_index
#print axioms URMTreewidth.Batches.best_unrank
