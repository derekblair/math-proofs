import Mathlib.Tactic.Push
import MathProofs.SchreierDipole.Flat

/-! All abelian markings. Work outward from radius one. Each shell
supplies cycles before the next absence-of-relations hypothesis is used. -/
namespace SchreierDipole.Flat

def shell₂ : List (Site × List ℕ) :=
  [((0, 2), [2,0,2,0]), ((1, -2), [1,2,0,2]), ((1, 1), [2,0,1,0]),
   ((2, -2), [1,2,1,2]), ((2, -1), [1,2,1,0]), ((2, 0), [1,0,1,0])]

def shell₃ : List (Site × List ℕ) :=
  [((0, 3), [2,1,2,0,2,0,1,0]), ((1, -3), [1,2,1,2,0,1,0,2]),
   ((1, 2), [2,1,2,0,1,0,1,0]), ((2, -3), [1,2,0,2,0,2,1,0]),
   ((2, 1), [2,0,2,0,1,2,1,0]), ((3, -3), [1,2,1,2,0,2,1,0]),
   ((3, -2), [1,2,0,2,1,0,1,0]), ((3, -1), [2,0,1,2,1,2,1,0]),
   ((3, 0), [2,0,1,2,1,0,1,0])]

theorem checks₂ : shell₂.all (fun t => cert 1 2 t.1 t.2) := by decide +kernel
theorem checks₃ : shell₃.all (fun t => cert 2 3 t.1 t.2) := by decide +kernel
theorem contour : cert 3 4 (0, 0) [0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2] := by decide +kernel

private def atIndex (i j : Fin 7) : Site := ((i.val : ℤ) - 3, (j.val : ℤ) - 3)

private theorem enumerate (d : Site) (h : radius d ≤ 3) :
    ∃ i j : Fin 7, d = atIndex i j := by
  rcases d with ⟨i,j⟩
  simp only [radius, max_le_iff] at h
  refine ⟨⟨(i+3).toNat, by omega⟩, ⟨(j+3).toNat, by omega⟩, ?_⟩
  simp only [atIndex, Prod.mk.injEq]
  omega

theorem shells {d : Site} (h : radius d ≤ 3) (h' : 1 < radius d) :
    (radius d = 2 ∧ (d ∈ shell₂.map Prod.fst ∨ -d ∈ shell₂.map Prod.fst)) ∨
    (radius d = 3 ∧ (d ∈ shell₃.map Prod.fst ∨ -d ∈ shell₃.map Prod.fst)) := by
  have all : ∀ i j : Fin 7, let t := atIndex i j
      radius t ≤ 3 → 1 < radius t →
      (radius t = 2 ∧ (t ∈ shell₂.map Prod.fst ∨ -t ∈ shell₂.map Prod.fst)) ∨
      (radius t = 3 ∧ (t ∈ shell₃.map Prod.fst ∨ -t ∈ shell₃.map Prod.fst)) := by decide +kernel
  obtain ⟨i, j, rfl⟩ := enumerate d h
  exact all i j h h'

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)
    (ab : commutator G ≤ H) (proper : Proper H x y)

include ab proper in
theorem unit_free : free (periods H x y) 1 := by
  intro d hd hr
  have f (p q : Site) (ne : point H x y p ≠ point H x y q) :
      d ≠ q - p ∧ d ≠ p - q :=
    ⟨fun e => ne ((point_eq H x y ab p q).mpr (e ▸ hd)),
     fun e => ne ((point_eq H x y ab q p).mpr (e ▸ hd)).symm⟩
  obtain ⟨a, b, c⟩ := proper (point H x y 0)
  rw [point_east, zero_add] at a c
  rw [point_north H x y ab, zero_add] at b c
  have h₁ := f _ _ a
  have h₂ := f _ _ b
  have h₃ := f _ _ c
  have all : ∀ i j : Fin 7, let t := atIndex i j
      radius t ≤ 1 →
      (t ≠ (1,0) - 0 ∧ t ≠ 0 - (1,0)) →
      (t ≠ (0,1) - 0 ∧ t ≠ 0 - (0,1)) →
      (t ≠ (0,1) - (1,0) ∧ t ≠ (1,0) - (0,1)) → t = 0 := by decide +kernel
  obtain ⟨i, j, rfl⟩ := enumerate d (by omega)
  exact all i j hr h₁ h₂ h₃

include ab in
theorem run_shell {n k : ℕ} {book : List (Site × List ℕ)}
    (hf : free (periods H x y) n) (hall : book.all (fun t => cert n k t.1 t.2))
    {d : Site} (hd : d ∈ periods H x y)
    (hm : d ∈ book.map Prod.fst ∨ -d ∈ book.map Prod.fst) : Simple (Edge H x y) (2^k) := by
  have run (p : Site) (hp : p ∈ periods H x y) (hh : p ∈ book.map Prod.fst) :
      Simple (Edge H x y) (2^k) := by
    obtain ⟨⟨z, w⟩, hw, rfl⟩ := List.mem_map.mp hh
    exact simple H x y ab hf hp (List.all_eq_true.mp hall _ hw)
  exact hm.elim (run d hd) (run (-d) ((periods H x y).neg_mem hd))

include ab proper in
theorem bound : Simple (Edge H x y) 4 ∨ Simple (Edge H x y) 8 ∨ Simple (Edge H x y) 16 := by
  have hf := unit_free H x y ab proper
  by_cases h₂ : free (periods H x y) 2
  · by_cases h₃ : free (periods H x y) 3
    · exact .inr (.inr (simple H x y ab h₃ (periods H x y).zero_mem contour))
    · unfold free at h₃
      push Not at h₃
      obtain ⟨d, hd, hr, hn⟩ := h₃
      have hl : 2 < radius d := Nat.lt_of_not_ge fun h => hn (h₂ _ hd h)
      rcases shells hr (by omega) with ⟨he, _⟩ | ⟨_, hm⟩
      · omega
      · exact .inr (.inl (run_shell H x y ab h₂ checks₃ hd hm))
  · unfold free at h₂
    push Not at h₂
    obtain ⟨d, hd, hr, hn⟩ := h₂
    have hl : 1 < radius d := Nat.lt_of_not_ge fun h => hn (hf _ hd h)
    rcases shells (by omega : radius d ≤ 3) hl with ⟨_, hm⟩ | ⟨he, _⟩
    · exact .inl (run_shell H x y ab hf checks₂ hd hm)
    · omega

end SchreierDipole.Flat
