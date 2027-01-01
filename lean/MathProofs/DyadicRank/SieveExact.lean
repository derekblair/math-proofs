import MathProofs.DyadicRank.SieveTree
import MathProofs.DyadicRank.IntegerCount
import MathProofs.DyadicRank.Orbits

/-! Reconstruct each off-diagonal leaf at a safe integer radius,
then subtract the coincidences over the integers. The normalization
division is performed only after that subtraction. -/
noncomputable section
namespace DyadicRank.Sieve
open Hier Sparse
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem lift_one : lift (fun _ : V => 1) = fun _ => 1 := by
  funext x
  simp [lift]

def paths (zs : List (Weight V)) : List (Weights V) := zs.map (fun z => [z])

theorem leaf_eq (o : Order V) (N : V → List V) (R W : ℕ) (zs : List (Weight V))
    (u v : Weight V) (hu : small W u) (hv : small W v) (h : ∀ z ∈ zs, small W z) :
    (exactOn false o N R W (paths zs) u v : ℚ) =
      run o N R false ((zs.map lift).map (fun z => [z])) (lift u) (lift v) := by
  have hw : ∀ ws ∈ paths zs, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ) := by
    intro ws hm z hz
    obtain ⟨w,he,rfl⟩ := List.mem_map.mp hm
    rw [List.mem_singleton.mp hz]
    exact h _ he
  rw [exactOn_eq _ _ _ _ _ _ _ _ hu hv hw]
  have he := count_cast ℚ false o N _ (build_ok N (depth o) o.vertices) R (paths zs) u v
  simpa only [run, paths, liftPath, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, build] using! he.symm

def labeled (o : Order V) (N : V → List V) (R M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) : ℤ :=
  visit (· - ·) p w (fun zs => exactOn false o N R (envelope M p) (paths zs) u v)

theorem labeled_eq (o : Order V) (N : V → List V) (R M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    (labeled o N R M u v w : ℚ) = inject o N R (lift u) (lift v) (fun i => lift (w i)) := by
  unfold labeled inject
  apply visit_eq p M w hm hw
  intro zs _ hz
  exact leaf_eq _ _ _ _ _ _ _ (fun x => (hu x).trans (Int.ofNat_le.mpr (initial M p hm)))
    (fun x => (hv x).trans (Int.ofNat_le.mpr (initial M p hm))) hz

open scoped Classical in
theorem literal (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x) (R M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    labeled o N R M u v w = ∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin p → V, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [labeled_eq _ _ _ _ _ _ _ hm hu hv hw, raw_biclique _ _ _ hn]
  simp [lift]

section
variable {X : Type} [Fintype X] [LinearOrder X]

def normalized (o : Order X) (N : X → List X) (R p : ℕ) : ℕ :=
  (labeled o N R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)).natAbs /
    (2 * p.factorial)

theorem normalized_eq (o : Order X) (N : X → List X) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) :
    normalized o N R p = copies (fun x => (N x).toFinset) p := by
  have h : small 1 (fun _ : X => 1) := by intro x; simp
  have he := labeled_eq o N R 1 _ _ (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)
  rw [inject_eq] at he
  simp only [lift_one] at he
  rw [← bicliqueCount_eq o _ (by simpa using hn) (by simpa using hs), bicliqueCount,
    ← he, Rat.num_intCast]
  rfl

end
end DyadicRank.Sieve
