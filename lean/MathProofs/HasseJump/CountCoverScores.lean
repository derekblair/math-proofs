import MathProofs.HasseJump.CountSparseRun

/-! # The smallest window obtainable by changing weights off the covers

Spanning on all relations was required because the table invariant also
applies to partial selections. We may still change the input to that
invariant. Erasing off-cover weights leaves every feasible score alone.
-/

namespace HasseJump.CountProgram.Window
open Finset Sheets HasseTreedepth Param
open SignedDecisions (score bit Selection)
open Binary (Word pairs value)
open PrefixRank (fiber)

section
variable {n : ℕ} (E : Arcs (Fin n)) (v : Weight (Fin n))

def onArcs : Weight (Fin n) := fun e => if E e.1 e.2 then v e else 0

private def cut (T : Arcs (Fin n)) : Arcs (Fin n) := fun i j => T i j && E i j

private theorem cut_score (T : Arcs (Fin n)) :
    score (onArcs E v) T = score v (cut E T) := by
  have h : arcsOf (cut E T) = (arcsOf T).filter (fun e => E e.1 e.2 = true) := by
    apply Finset.ext
    rintro ⟨i,j⟩
    rw [mem_filter,mem_arcsOf,mem_arcsOf,cut,Bool.and_eq_true]
  simp only [score,h,sum_filter,onArcs]

theorem score_inside {T : Arcs (Fin n)} (sub : ∀ i j, T i j = true → E i j = true) :
    score (onArcs E v) T = score v T := by
  unfold score
  apply sum_congr rfl
  rintro ⟨i,j⟩ h
  exact if_pos (sub i j (mem_arcsOf.mp h))

theorem mem_onArcs (z : ℤ) :
    z ∈ sparse (onArcs E v) ↔ ∃ T : Arcs (Fin n), OutOk T ∧
      (∀ i j, T i j = true → E i j = true) ∧ score v T = z := by
  rw [mem_sparse]
  constructor
  · rintro ⟨T,o,rfl⟩
    refine ⟨cut E T,?_,?_,(cut_score E v T).symm⟩
    · exact fun i j k h g => o i j k (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp g).1
    · exact fun _ _ h => (Bool.and_eq_true_iff.mp h).2
  · rintro ⟨T,o,sub,rfl⟩
    exact ⟨T,o,score_inside E v sub⟩

/-- Minimal even among windows for arbitrary completions of the weights. -/
theorem onArcs_le {u : Weight (Fin n)} (agree : ∀ i j, E i j = true → v (i,j) = u (i,j))
    {H : Finset ℤ} (span : Spans u H) : sparse (onArcs E v) ⊆ H := by
  intro z hz
  obtain ⟨T,o,sub,rfl⟩ := (mem_onArcs E v z).mp hz
  have eq : score v T = score u T := by
    unfold score
    apply sum_congr rfl
    rintro ⟨i,j⟩ h
    exact agree i j (sub i j (mem_arcsOf.mp h))
  rw [eq]
  exact span T o

theorem onArcs_subset : sparse (onArcs E v) ⊆ sparse v :=
  onArcs_le E v (fun _ _ _ => rfl) (sparse_span v)

end

variable (P : Poset) (v : Weight (Fin P.code.N))

def effective := onArcs (coversB P.code.rel) v

theorem family_effective (z : ℤ) : family P (effective P v) z = family P v z := by
  classical
  apply Finset.ext
  intro T
  rw [family,family,mem_filter,mem_filter]
  constructor
  · rintro ⟨h,f,e⟩
    exact ⟨h,f,(score_inside _ v f.1).symm.trans e⟩
  · rintro ⟨h,f,e⟩
    exact ⟨h,f,(score_inside _ v f.1).trans e⟩

def trimmed (zs : List ℤ) :=
  compile (sparse (effective P v)) P (effective P v) zs

theorem trimmed_counts (zs : List ℤ) (bits : Word) :
    (histogram (trimmed P v zs) bits).map value =
      zs.map fun z => (fiber bit (family P v z) (decisions P bits)).card := by
  rw [trimmed,compiled_counts _ _ _ (sparse_span _)]
  simp only [family_effective]

theorem trimmed_index (zs : List ℤ) (j : ℕ) (hj : j < zs.length) :
    let x := trimmed P v zs
    let bits := fun S : Selection (Fin P.code.N) => (pairs P.code.N).map fun e => bit e S
    let rank := fun S => (indexed x j false (bits S)).2
    let recover := fun i => (indexed x j true i).1
    let F := family P v zs[j]
    (∀ S ∈ F, value (rank S) < F.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < F.card → ∃ S ∈ F, value (rank S) = value i ∧ recover i = bits S := by
  have h := compiled_index _ P (effective P v) (sparse_span _) zs j hj
  simp only [family_effective] at h
  exact h

end HasseJump.CountProgram.Window
