import MathProofs.DyadicRank.MomentTwinRoles

/-! Outgoing and incoming labels may differ. The middle test uses
two representative rows of bits. Their diagonal values are immaterial. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Tape.Formula Sieve.Pinned
variable {n p : ℕ} {R : Type} [CommRing R]

structure Plan (n : ℕ) where
  left : Fin n → Fin n
  right : Fin n → Fin n
  arc : Fin n → Fin n → Bool

abbrev Pair (n : ℕ) := Fin n × Fin n

def Plan.Sound (P : Plan n) (N : Fin n → List (Fin n)) : Prop :=
  (∀ x a, a ≠ x → (P.arc (P.left x) a = true ↔ a ∈ N x)) ∧
  (∀ y a, a ≠ y → (P.arc a (P.right y) = true ↔ y ∈ N a))

def Plan.key (P : Plan n) (x y : Fin n) : Pair n := (P.left x,P.right y)

def Plan.jobs (P : Plan n) := (univ.image P.left) ×ˢ (univ.image P.right)

theorem Plan.mem_jobs (P : Plan n) (x y : Fin n) : P.key x y ∈ P.jobs :=
  mem_product.mpr ⟨mem_image_of_mem _ (mem_univ x),mem_image_of_mem _ (mem_univ y)⟩

def Plan.first (P : Plan n) (p : ℕ) (t : Pair n) (x : Fin n) : Expr n p :=
  if P.left x = t.1 then .leaf (.inl false,x) else .lit 0

def Plan.last (P : Plan n) (p : ℕ) (t : Pair n) (y : Fin n) : Expr n p :=
  if P.right y = t.2 then .leaf (.inl true,y) else .lit 0

def Plan.mid (P : Plan n) (p : ℕ) (t : Pair n) (i : Fin p) (a : Fin n) : Expr n p :=
  if P.arc t.1 a && P.arc a t.2 then .leaf (.inr i,a) else .lit 0

def Plan.part (P : Plan n) (p : ℕ) (t : Pair n) :=
  inject univ (p+2) (rows (P.first p t) (P.last p t) (P.mid p t))

def Plan.piece (P : Plan n) (z : Role p × Fin n → R) (t : Pair n)
    (x y : Fin n) (f : Fin p → Fin n) :=
  contribution z (P.first p t) (P.last p t) (P.mid p t) x y f

theorem Plan.off_key (P : Plan n) (z : Role p × Fin n → R) (t : Pair n)
    (x y : Fin n) (f : Fin p → Fin n) (h : t ≠ P.key x y) :
    P.piece z t x y f = 0 := by
  by_cases hx : P.left x = t.1
  · have hy : P.right y ≠ t.2 := fun he => h (Prod.ext hx.symm he.symm)
    simp [Plan.piece,contribution,Plan.last,hy,value]
  · simp [Plan.piece,contribution,Plan.first,hx,value]

end DyadicRank.MomentTwin
