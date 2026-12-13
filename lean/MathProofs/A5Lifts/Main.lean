import MathProofs.A5Lifts.K33
import MathProofs.A5Lifts.Cube
import MathProofs.A5Lifts.Examples
import MathProofs.A5Lifts.Orbit

/-! # Sharp dyadic bounds and the exceptional cube assignments -/
namespace A5Lifts
open EGLinearC3 SimpleGraph

theorem k33_gauged (c : Labels .k33) : Short .k33 c := by
  rcases coverK c (by simp [Agrees]) with h | ⟨_, e, _⟩
  · exact h
  · simp at e

theorem exceptional_iff (c : Labels .q3) : ¬ Short .q3 c ↔ c ∈ Set.range parameter := by
  constructor
  · intro h
    rcases coverQ c (by simp [Agrees]) with hs | ⟨r, hr, g, hg⟩
    · exact (h hs).elim
    obtain ⟨i, hi⟩ := rep_exists hr
    exact ⟨(i, g), by rw [hg, hi]; rfl⟩
  · rintro ⟨⟨i, g⟩, rfl⟩
    exact ((exceptional_extreme _ (rep_mem i)).transport (twistIso g (representative i))).1

theorem cube_extreme (c : Labels .q3) (hc : ¬ Short .q3 c) : Extreme c := by
  obtain ⟨⟨i, g⟩, rfl⟩ := (exceptional_iff _).mp hc
  exact (exceptional_extreme _ (rep_mem i)).transport (twistIso g (representative i))

theorem cube_count : {c : Labels .q3 | ¬ Short .q3 c}.ncard = 960 := by
  have he : {c : Labels .q3 | ¬ Short .q3 c} = Set.range parameter :=
    Set.ext fun c => exceptional_iff c
  rw [he, parameter_count]

/-- The exceptional assignments form exactly 16 free simultaneous conjugation orbits. -/
theorem cube_orbits :
    (∀ c : Labels .q3, ¬ Short .q3 c ↔ ∃ i : Fin 16, ∃ g : A, c = twist g (representative i)) ∧
    (∀ (i j : Fin 16) (g : A), twist g (representative i) = representative j → i = j ∧ g = 1) := by
  refine ⟨fun c => ?_, fun _ _ _ => unique_conjugator⟩
  rw [exceptional_iff]
  exact ⟨fun ⟨⟨i, g⟩, h⟩ => ⟨i, g, h.symm⟩, fun ⟨i, g, h⟩ => ⟨(i, g), h.symm⟩⟩

private theorem small {V : Type*} {G : SimpleGraph V} {n k b : ℕ}
    (h : HasSimpleCycle G.Adj n) (e : n = 2 ^ k) (hk : 2 ≤ k) (hb : n ≤ b) :
    HasSmallDyadicCycle G.Adj b := by
  subst n
  exact ⟨k, hk, hb, h.2⟩

private theorem short_small {B : BaseKind} {c : Labels B} {b : ℕ} (hb : 16 ≤ b)
    (h : Short B c) : HasSmallDyadicCycle (lift B c).Adj b := by
  rcases h with h | h | h
  · exact small h (k := 2) rfl (by decide) (by omega)
  · exact small h (k := 3) rfl (by decide) (by omega)
  · exact small h (k := 4) rfl (by decide) hb

/-- All A₅ voltage assignments on the complete bipartite graph, including
assignments generating a proper subgroup after tree normalization. -/
theorem k33_bound (α : Fin 6 → Fin 6 → alternatingGroup (Fin 5))
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    ∃ u, ∃ p : (voltageLift K33 α hα).Walk u u, p.IsCycle ∧
      (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) := by
  have h := gauge_reduction_K33 α hα (b := 16)
    (fun c => short_small (by decide) (k33_gauged c))
  obtain ⟨k, hk, hb, hcy⟩ := h.exists_hasSimpleCycle
  obtain ⟨u, p, hc, hp⟩ := hcy.exists_isCycle
  refine ⟨u, p, hc, ?_⟩
  have hu : k < 5 := by
    by_contra! hz
    have := Nat.pow_le_pow_right (n := 2) (by decide) hz
    omega
  rw [hp]
  interval_cases k <;> decide

/-- All A₅ voltage assignments on the cube. Each cycle is simple in the lift. -/
theorem cube_bound (α : Fin 8 → Fin 8 → alternatingGroup (Fin 5))
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    ∃ u, ∃ p : (voltageLift Q3 α hα).Walk u u, p.IsCycle ∧
      (p.length = 4 ∨ p.length = 8 ∨ p.length = 16 ∨ p.length = 32) := by
  have h : HasSmallDyadicCycle (voltageLift Q3 α hα).Adj 32 := by
    apply gauge_reduction_Q3
    intro c
    by_cases hc : Short .q3 c
    · exact short_small (by decide) hc
    · exact small (cube_extreme c hc).2.1 (k := 5) rfl (by decide) (by decide)
  obtain ⟨k, hk, hb, hcy⟩ := h.exists_hasSimpleCycle
  obtain ⟨u, p, hc, hp⟩ := hcy.exists_isCycle
  refine ⟨u, p, hc, ?_⟩
  have hu : k < 6 := by
    by_contra! hz
    have := Nat.pow_le_pow_right (n := 2) (by decide) hz
    omega
  rw [hp]
  interval_cases k <;> decide

/-- Simple cycles measured by Mathlib walk length. -/
def Cycle {V : Type*} (G : SimpleGraph V) (n : ℕ) :=
  ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = n

theorem cycle_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    Cycle G n ↔ HasSimpleCycle G.Adj n := by
  constructor
  · rintro ⟨u,p,hp,rfl⟩
    exact hasSimpleCycle_of_isCycle hp
  · exact fun h => h.exists_isCycle

theorem k33_attained :
    ∃ c : Fin 4 → alternatingGroup (Fin 5),
    let G := lift .k33 c
    G.Connected ∧ ¬ Cycle G 4 ∧ ¬ Cycle G 8 ∧ Cycle G 16 := by
  refine ⟨labels .k33 k33Example, ?_⟩
  simp only [cycle_iff]
  exact k33_sharp

def First32 (G : SimpleGraph (Vertex .q3)) :=
  ¬ Cycle G 4 ∧ ¬ Cycle G 8 ∧ ¬ Cycle G 16 ∧ Cycle G 32

theorem first32_iff (c : Labels .q3) : First32 (lift .q3 c) ↔ ¬ Short .q3 c := by
  simp only [First32, cycle_iff]
  constructor
  · exact fun ⟨a,b,d,_⟩ h => h.elim a (fun e => e.elim b d)
  · intro h
    exact ⟨fun e => h (.inl e), fun e => h (.inr (.inl e)), fun e => h (.inr (.inr e)),
      (cube_extreme c h).2.1⟩

/-- Exact extremal count in the fixed gauge and connectedness of every extremizer. -/
theorem cube_sharp :
    {c : Fin 5 → alternatingGroup (Fin 5) | First32 (lift .q3 c)}.ncard = 960 ∧
    (∀ c : Fin 5 → alternatingGroup (Fin 5), First32 (lift .q3 c) → (lift .q3 c).Connected) := by
  refine ⟨?_, fun c hc => (cube_extreme c ((first32_iff c).mp hc)).2.2⟩
  change {c : Labels .q3 | First32 (lift .q3 c)}.ncard = 960
  simp only [first32_iff]
  exact cube_count

theorem cube_attained : ∃ c : Labels .q3, (lift .q3 c).Connected ∧ First32 (lift .q3 c) :=
  ⟨labels .q3 firstCube, extreme1.2.2, (first32_iff _).mpr extreme1.1⟩

end A5Lifts
