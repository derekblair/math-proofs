import MathProofs.HasseJump.BagDetourCuts

/-! # Potential bags via links outside the bag

We need only the two elementary conditions on a candidate. The
prefix algorithm may emit supersets of the candidate directory.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U B S : Area n} {a b v : Fin n}

structure Candidate (G : Fin n → Fin n → Bool) (U B : Area n) : Prop where
  sub : B ⊆ U
  pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Link G (U \ B) x y
  shy : ∀ x ∈ U \ B, ¬ ∀ y ∈ B, Link G (U \ B) x y

def shore (G : Fin n → Fin n → Bool) (U B : Area n) (v : Fin n) : Area n :=
  B.filter fun x => linkBit G (U \ B) v x

theorem mem_shore : a ∈ shore G U B v ↔ a ∈ B ∧ Link G (U \ B) v a := by
  rw [shore,mem_filter,linkBit_iff]

theorem Candidate.proper (c : Candidate G U B) (out : v ∈ U \ B) :
    shore G U B v ⊂ B := by
  refine ⟨fun _ h => (mem_shore.mp h).1,fun sub => c.shy v out ?_⟩
  exact fun _ h => (mem_shore.mp (sub h)).2

/-- No first entry into B outside the shore is possible. The other
terminal reaches each shore vertex by the pair property. -/
theorem Candidate.minimal (c : Candidate G U B) (out : v ∈ U \ B) :
    Minimal G U (shore G U B v) := by
  let D := shore G U B v
  have sub : D ⊆ B := (c.proper out).1
  obtain ⟨z,mz,nz⟩ := Finset.exists_of_ssubset (c.proper out)
  have small : U \ B ⊆ U \ D := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun m => (mem_sdiff.mp hx).2 (sub m)⟩
  refine ⟨sub.trans c.sub,v,small out,z,mem_sdiff.mpr ⟨c.sub mz,nz⟩,
    fun eq => (mem_sdiff.mp out).2 (eq.symm ▸ mz),?_,?_⟩
  · intro h
    have inc : U \ D ⊆ (U \ B) ∪ (B \ D) := by
      intro x hx
      obtain ⟨m,no⟩ := mem_sdiff.mp hx
      by_cases b : x ∈ B
      · exact mem_union_right _ (mem_sdiff.mpr ⟨b,no⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,b⟩)
    obtain ⟨x,hx,hit⟩ := (h.mono inc).exit (mem_sdiff.mpr ⟨mz,nz⟩)
    exact (mem_sdiff.mp hx).2 (mem_shore.mpr ⟨(mem_sdiff.mp hx).1,hit⟩)
  intro x hx
  exact ⟨(mem_shore.mp hx).2.mono small,
    (c.pair z mz x (sub hx) (fun eq => nz (eq.symm ▸ hx))).mono small⟩

/-- Shrink a cut by inclusion. Each element of the reduced cut
is necessary, so restoring it links it to both terminals. -/
theorem shrink (sym : ∀ x y, G x y = G y x) (sub : S ⊆ U)
    (ma : a ∈ U \ S) (mb : b ∈ U \ S) (ne : a ≠ b)
    (blocked : ¬ Link G (U \ S) a b) :
    ∃ T ⊆ S, Minimal G U T ∧ ¬ Link G (U \ T) a b := by
  classical
  let good := S.powerset.filter fun X => ¬ Link G (U \ X) a b
  have start : S ∈ good := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,blocked⟩
  obtain ⟨T,mem,least⟩ := exists_min_image good Finset.card ⟨S,start⟩
  obtain ⟨part,stop⟩ := mem_filter.mp mem
  have inc := mem_powerset.mp part
  have small : U \ S ⊆ U \ T := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun m => (mem_sdiff.mp hx).2 (inc m)⟩
  refine ⟨T,inc,⟨inc.trans sub,a,small ma,b,small mb,ne,stop,?_⟩,stop⟩
  intro x hx
  have restored : Link G (U \ T.erase x) a b := by
    by_contra no
    have le := least (T.erase x)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),no⟩)
    exact (card_erase_lt_of_mem hx).not_ge le
  have add : U \ T.erase x ⊆ insert x (U \ T) := by
    intro y hy
    obtain ⟨m,no⟩ := mem_sdiff.mp hy
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun diff =>
      mem_sdiff.mpr ⟨m,fun h => no (mem_erase.mpr ⟨diff,h⟩)⟩)
  obtain ⟨p,q⟩ := (restored.mono add).split stop
  exact ⟨p,q.flip sym⟩

end HasseJump.Frontier.Detour
