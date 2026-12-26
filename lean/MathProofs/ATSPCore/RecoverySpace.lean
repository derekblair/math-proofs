import MathProofs.ATSPCore.Family
import MathProofs.ATSPCore.Budget

/-! A common polynomial capacity for the search bank, the exception
circuit, every depth-specific kit and the working storage of recovery. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit Emit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def reserve (n a b : ℕ) :=
  let g := obstructionGates n a b n
  6*n+6+live n g n + (n+1+(n+1+(1+lowFee n a b+prep n a b))) + resident n a b

namespace Poly
variable {s n a b : X → ℕ}

lemma checks (i : Poly s a) (g : Poly s b) : Poly s (fun x => testCost (a x) (b x)) := by
  simp only [testCost,cmpCost]
  with_reducible repeat' first | assumption | apply c | apply adder | apply add | apply mul

lemma engine (h : Poly s n) (i : Poly s a) (g : Poly s b) :
    Poly s (fun x => obstructionGates (n x) (a x) (b x) (n x)) := by
  unfold obstructionGates oracleCost gOracleCost gPruneCost cleanCost pairCost walkLayer
  with_reducible repeat' first | assumption | apply c | apply checks | apply add | apply mul

lemma spare (h : Poly s n) (i : Poly s a) (g : Poly s b) :
    Poly s (fun x => reserve (n x) (a x) (b x)) := by
  have e := engine h i g
  simp only [reserve,live,resident,familySize,prepCode,inletCount,prep,outletCount,inputBits,lowFee]
  with_reducible repeat' first
      | assumption | apply c | apply checks | apply net | apply program
      | apply add | apply mul

end Poly

theorem recovery_poly :
    ∃ e : ℕ, ∀ n a b L m N : ℕ, n ≤ N → a ≤ N → b ≤ N → L ≤ n → m ≤ n →
      reserve n a b + budget n a b L m ≤ (N+2)^e := by
  have h : Poly Sizes.N Sizes.n := Poly.input Sizes.labels
  have g : Poly Sizes.N Sizes.a := Poly.input Sizes.ports
  have r : Poly Sizes.N Sizes.b := Poly.input Sizes.width
  obtain ⟨e,t⟩ := polynomial
  have work : Poly Sizes.N (fun x => budget x.n x.a x.b x.L x.m) :=
    ⟨e,fun x => t _ _ _ _ _ _ x.labels x.ports x.width x.depth x.outside⟩
  obtain ⟨u,le⟩ := (Poly.spare h g r).add work
  exact ⟨u,fun n a b L m N hn ha hb hL hm => le ⟨n,a,b,L,m,N,hn,ha,hb,hL,hm⟩⟩

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def recoveryPeak (a : Instance V I b) (L m : ℕ) (x : Option (Mask V)) :=
  N₀+1 + max (6*N₀+6+live N₀ (obstructionGates N₀ A₀ b (cap V L)) (min m N₀))
    (N₀+1+(1+(resumeBill a L x).2))

theorem peak_poly :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] (b : ℕ) (a : Instance V I b)
      (L m : ℕ) (x : Option (Mask V)) (N : ℕ),
      Fintype.card V ≤ N → Fintype.card I ≤ N → b ≤ N →
      recoveryPeak a L m x + resident (Fintype.card V) (Fintype.card I) b ≤ (N+2)^e := by
  obtain ⟨e,poly⟩ := recovery_poly
  refine ⟨e,?_⟩
  intro V I fV fI b a L m x N hn ha hb
  have t : cap V L ≤ Fintype.card V := by unfold cap; omega
  have g := monotone_gates t (Fintype.card I) b
  have tm := Nat.mul_le_mul_right (4*Fintype.card V+10)
    (Nat.add_le_add_right (min_le_right m (Fintype.card V)) 1)
  let j := (univ \ subsetOf (x.getD (fun _ => true))).card
  apply le_trans _ (poly _ _ _ (cap V L) j N hn ha hb t (card_le_univ _))
  unfold recoveryPeak reserve live budget
  cases x <;> simp only [resumeBill,dispatchCap,j,Option.getD_some] <;> omega

end ATSPCore.Meter
