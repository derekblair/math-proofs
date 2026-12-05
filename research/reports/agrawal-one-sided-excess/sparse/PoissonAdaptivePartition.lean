import Mathlib
namespace AgrawalIV1

def signedCountPartition (k stop : ℕ) : List (ℕ×ℕ×ℕ) → Prop
  | [] => k=stop
  | (u,v,_)::R => k=u ∧ u≤ v ∧ v< stop ∧ signedCountPartition (v+1) stop R

def signedAdaptiveLast (R D x y K u : ℕ) : ℕ :=
  let midpoint := (x+y)/2048
  let radius := R*Nat.sqrt (y/1024)
  let distance := (u-midpoint)+(midpoint-u)
  min K (u+(distance-radius)/D)

theorem signedAdaptiveLast_bounds {R D x y K u : ℕ} (hu : u ≤ K) :
    u ≤ signedAdaptiveLast R D x y K u ∧ signedAdaptiveLast R D x y K u ≤ K := by
  unfold signedAdaptiveLast
  exact ⟨le_min hu (Nat.le_add_right _ _),min_le_left _ _⟩

def signedAdaptiveRows (R D x y K : ℕ) (mode : ℕ → ℕ) : ℕ → ℕ → List (ℕ×ℕ×ℕ)
  | 0, _ => []
  | fuel+1, u =>
    if u ≤ K then
      let v := signedAdaptiveLast R D x y K u
      (u,v,mode u) :: signedAdaptiveRows R D x y K mode fuel (v+1)
    else []

theorem signedAdaptiveRows_partition (R D x y K : ℕ) (mode : ℕ → ℕ) (fuel u : ℕ)
    (hu : u ≤ K+1) (hf : K+1-u ≤ fuel) :
    signedCountPartition u (K+1) (signedAdaptiveRows R D x y K mode fuel u) := by
  induction fuel generalizing u with
  | zero =>
    have E : u=K+1 := by omega
    simp [signedAdaptiveRows,signedCountPartition,E]
  | succ fuel ih =>
    rw [signedAdaptiveRows]
    split
    · rename_i h
      have H := signedAdaptiveLast_bounds (R:=R) (D:=D) (x:=x) (y:=y) h
      exact ⟨rfl,H.1,Nat.lt_succ_of_le H.2,ih _ (by omega) (by omega)⟩
    · change u=K+1
      omega

theorem signedAdaptiveRows_modes (R D x y K : ℕ) (mode : ℕ → ℕ) (fuel u : ℕ) :
    ∀ a ∈ signedAdaptiveRows R D x y K mode fuel u, a.2.2 = mode a.1 := by
  induction fuel generalizing u with
  | zero => simp [signedAdaptiveRows]
  | succ fuel ih =>
    rw [signedAdaptiveRows]
    split
    · intro a h
      rcases List.mem_cons.1 h with h | h
      · subst a
        rfl
      · exact ih _ _ h
    · simp

set_option maxRecDepth 40000 in
theorem signedAdaptiveRows_first_length :
    (signedAdaptiveRows 1 8 16 32 32768 (fun _ => 0) 32769 0).length = 75 := by
  decide +kernel

#print axioms signedAdaptiveRows_partition
#print axioms signedAdaptiveRows_modes
#print axioms signedAdaptiveRows_first_length
end AgrawalIV1
