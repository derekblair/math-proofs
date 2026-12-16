import Gram
import Cliques

open Matrix
open scoped BigOperators

namespace ForcedExternal
section GraphMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

def adjMatrix : Matrix V V ℤ := Matrix.of (fun a b => if adj a b then 1 else 0)
def allOnes : Matrix V V ℤ := Matrix.of (fun _ _ => 1)

theorem square_entry (symm : ∀ u v, adj u v ↔ adj v u) (x y : V) :
    (adjMatrix adj * adjMatrix adj) x y = ((common adj x y).card : ℤ) := by
  rw [Matrix.mul_apply]
  simp only [adjMatrix, Matrix.of_apply]
  have e : ∀ b, (if adj x b then (1:ℤ) else 0) * (if adj b y then 1 else 0) =
      if adj x b ∧ adj y b then 1 else 0 := by
    intro v
    by_cases h : adj x v <;> by_cases h' : adj y v <;> simp [h,h',symm v y]
  simp_rw [e]
  unfold common
  rw [← Finset.sum_filter]
  simp

theorem srg_from_adjacency_polynomial
    (symm : ∀ u v, adj u v ↔ adj v u) (irr : ∀ v, ¬ adj v v)
    (hB : adjMatrix adj * adjMatrix adj =
      6 • adjMatrix adj + 27 • (1 : Matrix V V ℤ) + 9 • allOnes (V := V)) :
    (∀ x, (neighbors adj x).card = 36) ∧
    (∀ x y, adj x y → (common adj x y).card = 15) ∧
    (∀ x y, x ≠ y → ¬adj x y → (common adj x y).card = 9) := by
  have h : ∀ x y, ((common adj x y).card : ℤ) =
      6*(if adj x y then 1 else 0) + 27*(if x=y then 1 else 0)+9 := by
    intro x y
    have H : (adjMatrix adj * adjMatrix adj) x y =
       (6 • adjMatrix adj + 27 • (1 : Matrix V V ℤ) + 9 • allOnes (V := V)) x y :=
      congrArg (fun M : Matrix V V ℤ => M x y) hB
    rw [square_entry adj symm x y] at H
    change ((common adj x y).card : ℤ) = _ at H
    simp only [Matrix.add_apply, Matrix.smul_apply] at H
    simpa [adjMatrix, allOnes, Matrix.one_apply, nsmul_eq_mul] using H
  refine ⟨?_,?_,?_⟩
  · intro x
    have E : common adj x x = neighbors adj x := by ext u; simp [common, neighbors]
    have H := h x x
    rw [E] at H
    simp [irr x] at H
    exact_mod_cast H
  · intro x y axy
    have nxy : x ≠ y := fun e => irr x (by simpa [e] using axy)
    have H := h x y
    simp [axy, nxy] at H
    exact_mod_cast H
  · intro x y nxy no
    have H := h x y
    simp [no,nxy] at H
    exact_mod_cast H

theorem polynomial_forces_clique_uniqueness
    (symm : ∀ u v, adj u v ↔ adj v u) (irr : ∀ v, ¬ adj v v)
    (size : Fintype.card V = 117)
    (hB : adjMatrix adj * adjMatrix adj =
      6 • adjMatrix adj + 27 • (1 : Matrix V V ℤ) + 9 • allOnes (V := V))
    (C D : Finset V) (hc : C.card = 13) (hd : D.card = 13)
    (hC : isClique adj C) (hD : isClique adj D)
    {x y : V} (hxy : x ≠ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxD : x ∈ D) (hyD : y ∈ D) : C = D := by
  obtain ⟨reg,lamb,_⟩ := srg_from_adjacency_polynomial adj symm irr hB
  exact thirteen_clique_edge_unique adj C D hc hd hC hD size symm irr reg lamb hxy hxC hyC hxD hyD

/-- Combined graph conclusion, with the actual combinatorial entry-count identities
as hypotheses on the two rectangular incidence matrices and group matrices. -/
theorem tangent_gram_forces_srg
    {T P : Type*} [Fintype T] [Fintype P] [DecidableEq T]
    (X : Matrix V T ℤ) (K : Matrix P T ℤ)
    (S : Matrix V V ℤ) (Jt C : Matrix T T ℤ) (H : Matrix V P ℤ)
    (symm : ∀ a b, adj a b ↔ adj b a) (irr : ∀ a, ¬adj a a)
    (hB : adjMatrix adj = 9 + allOnes - S - X*Xᵀ)
    (hgram : Xᵀ*X = 12 • (1 : Matrix T T ℤ) + Jt - C - Kᵀ*K)
    (hJ : X*Jt*Xᵀ = 81 • allOnes)
    (hC : X*C*Xᵀ = 6 • allOnes + 3 • S)
    (hK : X*Kᵀ = H) (hK' : K*Xᵀ = Hᵀ) (hH : H*Hᵀ = 27 • allOnes)
    (hGroups : S*X = X*C) (hGroups' : Xᵀ*S = C*Xᵀ)
    (hyj : (X*Xᵀ)*allOnes = 81*allOnes)
    (hjy : allOnes*(X*Xᵀ) = 81*allOnes)
    (hss : S*S = 9*S) (hjj : allOnes*allOnes = (117 : Matrix V V ℤ)*allOnes)
    (hjs : allOnes*S = 9*allOnes) (hsj : S*allOnes = 9*allOnes) :
    (∀ a, (neighbors adj a).card = 36) ∧
    (∀ a b, adj a b → (common adj a b).card = 15) ∧
    (∀ a b, a ≠ b → ¬adj a b → (common adj a b).card = 9) := by
  let Y := X*Xᵀ
  have yy : Y*Y = 12*Y + 48*allOnes - 3*S := by
    simpa [Y, nsmul_eq_mul] using
      tangent_gram_square X K allOnes S Jt C H hgram hJ hC hK hK' hH
  have sy : S*Y = 6*allOnes + 3*S := by
    calc
      _ = (S*X)*Xᵀ := by simp only [Y, Matrix.mul_assoc]
      _ = _ := by rw [hGroups]; simpa [nsmul_eq_mul] using hC
  have ys : Y*S = 6*allOnes + 3*S := by
    calc
      _ = X*(Xᵀ*S) := by simp only [Y, Matrix.mul_assoc]
      _ = (X*C)*Xᵀ := by rw [hGroups', Matrix.mul_assoc]
      _ = _ := by simpa [nsmul_eq_mul] using hC
  have Z := adjacency_polynomial allOnes S Y yy ys sy hyj hjy hss hjj hjs hsj
  dsimp only at Z
  change adjMatrix adj = 9+allOnes-S-Y at hB
  rw [← hB] at Z
  apply srg_from_adjacency_polynomial adj symm irr
  simpa [nsmul_eq_mul] using Z

#print axioms tangent_gram_forces_srg
#print axioms srg_from_adjacency_polynomial
#print axioms polynomial_forces_clique_uniqueness
end GraphMatrix
end ForcedExternal
