module

public import K4D9P.Box

/-!
K4D9P.Aut — Aut(F) transport for the (4,3) jobs at Δ = 9 (phase B1 link; native, Neon review pending). Mathlib.
The vector list gen/vectors43.json holds one representative per Aut(F)-orbit: canon(m) = min_p (m_{p 0}, …, m_{p 3}) over the
automorphisms p of F. `Hyp.relabel`: a configuration for m relabelled by an automorphism σ of F is a configuration for any m′ with
m′_x ≤ m_{σ x}. `job_aut`: a job is impossible if every residual box vector is mapped by some automorphism into the refuted list.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

/-- the 24 permutations of {0,1,2,3} -/
def perms4 : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

theorem perms4_ok : ∀ p ∈ perms4, (∀ a < 4, p.getD a 0 < 4) ∧ (∀ a < 4, ∀ b < 4, p.getD a 0 = p.getD b 0 → a = b) := by
  decide

/-- p is an automorphism of the pattern F on {0..3} -/
def isAut (F : List (Nat × Nat)) (p : List Nat) : Bool :=
  (List.range 4).all fun x => (List.range 4).all fun y => isF F (p.getD x 0) (p.getD y 0) == isF F x y

/-- the vector m read through p: (m_{p 0}, …, m_{p 3}) -/
def permV (p m : List Nat) : List Nat := (List.range 4).map fun x => m.getD (p.getD x 0) 0

theorem permV_getD (p m : List Nat) (x : Nat) (hx : x < 4) : (permV p m).getD x 0 = m.getD (p.getD x 0) 0 := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

omit [Fintype V] in
theorem image_perm4 (σ : Nat → Nat) (hσ : ∀ a < 4, σ a < 4) (hinj : ∀ a < 4, ∀ b < 4, σ a = σ b → a = b) :
    (Finset.range 4).image σ = Finset.range 4 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hσ a (Finset.mem_range.1 ha))
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]

/-- relabel U by an automorphism σ of F -/
theorem Hyp.relabel (H : Hyp G C uu e q cq F m) (σ : Nat → Nat) (hσ : ∀ a < 4, σ a < 4)
    (hinj : ∀ a < 4, ∀ b < 4, σ a = σ b → a = b) (hF : ∀ x < 4, ∀ y < 4, isF F (σ x) (σ y) = isF F x y)
    (m' : List Nat) (hm : ∀ x < 4, m'.getD x 0 ≤ m.getD (σ x) 0) : Hyp G C (fun x => uu (σ x)) e q cq F m' := by
  have himg := image_perm4 σ hσ hinj
  have hU : Uset (fun x => uu (σ x)) = Uset uu := by
    unfold Uset
    rw [show (fun x => uu (σ x)) = uu ∘ σ from rfl, ← Finset.image_image, himg]
  refine ⟨H.sc, H.free, H.deg, fun x hx y hy h => hinj x hx y hy (H.uinj _ (hσ x hx) _ (hσ y hy) h),
    H.einj, fun x hx a ha => H.ue _ (hσ x hx) a ha, ?_, H.cQ, H.cqlt, H.Fdeg, ?_⟩
  · intro x hx y hy hxy
    rw [← hF x hx y hy]
    exact H.gU _ (hσ x hx) _ (hσ y hy) (fun h => hxy (hinj x hx y hy h))
  · intro x hx
    rw [hU]
    exact le_trans (hm x hx) (H.nbig _ (hσ x hx))

/-- an Aut(F)-transported job: every residual box vector m has an automorphism p of F with permV p m in `bad`,
and no vector of `bad` has a configuration (for any labelling of U) -/
theorem job_aut {need : Nat} (H : HypJ G C uu e q cq F need) (v0 : V) {R bad : List (List Nat)}
    (hc : classOK F need R = true)
    (hb : (R.all fun m => perms4.any fun p => isAut F p && bad.contains (permV p m)) = true)
    (hbad : ∀ m ∈ bad, ∀ uu' : Nat → V, ¬ Hyp G C uu' e q cq F m) : False := by
  refine job_core H v0 hc fun m hm HH => ?_
  obtain ⟨p, hp, hpa⟩ := List.any_eq_true.1 (List.all_eq_true.1 hb m hm)
  rw [Bool.and_eq_true] at hpa
  obtain ⟨hσ, hinj⟩ := perms4_ok p hp
  have hF : ∀ x < 4, ∀ y < 4, isF F (p.getD x 0) (p.getD y 0) = isF F x y := by
    intro x hx y hy
    have := List.all_eq_true.1 (List.all_eq_true.1 hpa.1 x (List.mem_range.2 hx)) y (List.mem_range.2 hy)
    simpa using this
  exact hbad _ (List.contains_iff_mem.1 hpa.2) _
    (HH.relabel (fun x => p.getD x 0) hσ hinj hF (permV p m) (fun x hx => le_of_eq (permV_getD p m x hx)))

end K4D9P
end
