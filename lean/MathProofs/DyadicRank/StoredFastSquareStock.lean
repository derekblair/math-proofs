import MathProofs.DyadicRank.StoredFastSquareBlock

/-! All entries of a square share a single extra pool. Each
coefficient is encoded by a binary formula, including the inverse
factor in an output coefficient. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (Can Pool RingAt liftField constant total stock)
open Rank48 (Ix splitIndex)
open scoped Classical
variable {I J : Type} {q b m : ℕ}

def Ready4 (U : Pool I) (A : Block4 I q m) := ∀ i j, Can U 0 (A i j)

def Bought4 (U : Pool I) (c : ℕ) (A : Block4 I q m) :=
  ∃ W : Pool I, W.card ≤ c ∧ Ready4 (U ∪ W) A

theorem Ready4.mono {U W : Pool I} {A : Block4 I q m} (h : Ready4 U A) (hu : U ⊆ W) :
    Ready4 W A := fun i j => (h i j).mono hu le_rfl

theorem buy4 (U : Pool I) (m c : ℕ) (A : Block4 I q m) (h : ∀ i j, Can U c (A i j)) :
    Bought4 U (16^m*c) A := by
  obtain ⟨W,hw,he⟩ := stock univ (fun z : Fin (4^m) × Fin (4^m) => A z.1 z.2)
    (fun z _ => h z.1 z.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,← mul_pow,show (4:ℕ)*4 = 16 by decide] at hw
  exact ⟨W,hw,fun i j => he (i,j) (mem_univ _)⟩

variable [Fact q.Prime]

theorem linear4 (hq : q ≤ 2^b) (U : Pool I) (s : Finset J) (c : J → ZMod q)
    (v : J → RingAt I q) (hv : ∀ i ∈ s, Can U 0 (v i)) :
    Can U (1+s.card*(4*b+3)) (∑ i ∈ s, liftField I q (c i) * v i) :=
  total (a := 4*b+2) s (fun i => liftField I q (c i) * v i)
    (fun i hi => (constant U hq (c i)).mul (hv i hi))

theorem buyMix4 (hq : q ≤ 2^b) (U : Pool I) (m : ℕ) (c : Ix → ℤ)
    (A : Block4 I q (m+1)) (ha : Ready4 U A) :
    Bought4 U (16^m*(64*(b+1))) (mix4 m c A) := by
  refine buy4 U m _ (mix4 m c A) ?_
  intro u v
  have h := linear4 hq U univ (fun a => (c a : ZMod q))
    (fun a => A (splitIndex m (a.1,u)) (splitIndex m (a.2,v)))
    (fun a _ => ha (splitIndex m (a.1,u)) (splitIndex m (a.2,v)))
  rw [card_univ,show Fintype.card Ix = 16 by simp [Ix]] at h
  exact h.raise (by omega)

theorem buyOutput4 (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (U : Pool I) (m : ℕ)
    (A B : Block4 I q (m+1)) (hs : ∀ r ∈ range 48, Ready4 U (child4 m A B r)) :
    Bought4 U (16^(m+1)*(192*(b+1))) (dot4 (m+1) A B) := by
  refine buy4 U (m+1) _ (dot4 (m+1) A B) ?_
  intro x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (splitIndex m).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (splitIndex m).surjective y
  rw [← split4 ho m A B i j u v]
  have h := linear4 hq U (range 48) (fun r => weight4 q r (i,j))
    (fun r => child4 m A B r u v) (fun r hr => hs r hr u v)
  rw [card_range] at h
  exact h.raise (by omega)

end DyadicRank.StoredFast
