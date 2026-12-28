import MathProofs.DyadicRank.MomentPeelClosed

/-! Against any other closed colouring with equal or disjoint
rows on its false side, the second call retains fewer rows or
the same ones. The competing colouring is only a witness. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Finset
open MomentIsland (Closed part)
open MomentRediscover (Blocks)
open MomentTrace (rows)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool} {x : Fin n}

def Eligible (N : Input n) (f : Fin n → Bool) :=
  Closed N f ∧ Blocks (rows (part N f false) univ univ)

theorem eligible (hu : Undirected N) : Eligible N (colour N) := ⟨closed hu,peeled hu⟩

theorem uniform_of_block (hu : Undirected N) (hf : Eligible N f) (hx : f x = false) :
    Uniform N x := by
  have row (a : Fin n) (ha : a ∈ N x) :
      (N a).toFinset ∈ rows (part N f false) univ univ := by
    have he := (hf.1 x a ha).symm.trans hx
    exact mem_image.mpr ⟨a,mem_univ _,by rw [part,ite_eq_left he,inter_univ]⟩
  intro y hy z hz
  exact hf.2 _ (row y hy) _ (row z hz) x (List.mem_toFinset.mpr ((hu x y).mp hy))
    (List.mem_toFinset.mpr ((hu x z).mp hz))

theorem maximum (hu : Undirected N) (hf : Eligible N f) (hx : f x = false) :
    colour N x = false :=
  (peel_iff N x).mpr ⟨uniform_of_block hu hf hx,
    fun y hy => uniform_of_block hu hf ((hf.1 x y hy).symm.trans hx)⟩

theorem residual (hu : Undirected N) (hf : Eligible N f) :
    ∀ x, colour N x = true → f x = true := by
  intro x hx
  cases he : f x with
  | false => have h := maximum hu hf he; simp [hx] at h
  | true => rfl

end DyadicRank.MomentPeel
