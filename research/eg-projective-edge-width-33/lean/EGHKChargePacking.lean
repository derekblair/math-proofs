import Mathlib.Tactic

namespace EGHKChargePacking

/-- Cluster block counts, with the size-six blocks distinguished by type. -/
structure Packing where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  t29 : ℕ
  t30 : ℕ
  other6 : ℕ
  n7 : ℕ
  n8 : ℕ

namespace Packing

def sizeSix (p : Packing) : ℕ := p.t29+p.t30+p.other6

def seats (p : Packing) : ℕ :=
  p.n1+2*p.n2+3*p.n3+4*p.n4+5*p.n5+6*p.sizeSix+7*p.n7+8*p.n8

def lowerDeficit (p : Packing) : ℕ :=
  22*p.n1+14*p.n2+6*p.n3+16*p.n4+14*p.n5+
  6*p.t29+12*p.other6+14*p.n7+16*p.n8

/-- The threshold uses ordinary natural subtraction, but the separate
upper bound on seats makes it agree with the intended integer threshold. -/
def PositiveGain (p : Packing) (deficit : ℕ) : Prop :=
  p.lowerDeficit ≤ deficit ∧ deficit < 144 - 2*p.seats

/-- In the high-seat range every positive-gain packing uses exactly eleven
size-six blocks, and at most one of those is type 29. No other type can
occur. -/
theorem classify (p : Packing) (deficit : ℕ)
    (hmin : 64 ≤ p.seats) (hmax : p.seats ≤ 71)
    (hg : p.PositiveGain deficit) :
    p.seats = 66 ∧ p.sizeSix = 11 ∧
      p.n1 = 0 ∧ p.n2 = 0 ∧ p.n3 = 0 ∧ p.n4 = 0 ∧ p.n5 = 0 ∧
      p.n7 = 0 ∧ p.n8 = 0 ∧ p.other6 = 0 ∧ p.t29 ≤ 1 ∧
      p.t29+p.t30 = 11 := by
  rcases p with ⟨a,b,c,e,f,g,h,i,j,l⟩
  simp only [PositiveGain, seats, lowerDeficit, sizeSix] at *
  obtain ⟨hl,hu⟩ := hg
  have ha : a = 0 := by omega
  have he : e = 0 := by omega
  have h8 : l = 0 := by omega
  subst a; subst e; subst l
  simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] at *
  have h14 : b+f+j = 0 := by
    by_contra hn
    have hh : b+f+j = 1 := by omega
    have hk : 2*b+3*c+5*f+6*(g+h+i)+7*j = 64 := by omega
    have hc : c = 0 := by omega
    rcases (show b = 1 ∨ f = 1 ∨ j = 1 by omega) with hb | hf | hj <;> omega
  have hb : b = 0 := by omega
  have hf : f = 0 := by omega
  have hj : j = 0 := by omega
  subst b; subst f; subst j
  simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] at *
  have hk : 3*c+6*(g+h+i) = 66 ∨ 3*c+6*(g+h+i) = 69 := by omega
  rcases hk with hk | hk
  · have hc : c = 0 := by
      have hc1 : c ≤ 1 := by omega
      by_contra hn
      have : c = 1 := by omega
      omega
    have hi : i = 0 := by omega
    have hg1 : g ≤ 1 := by omega
    have ht : g+h = 11 := by omega
    subst c; subst i
    simp [ht, hg1]
  · have hc : c = 0 := by omega
    omega

theorem forbidden (p : Packing) (deficit : ℕ)
    (hmin : 64 ≤ p.seats) (hmax : p.seats ≤ 71)
    (hne : p.seats ≠ 66) : ¬ p.PositiveGain deficit :=
  fun h => hne (p.classify deficit hmin hmax h).1

/-- Both permitted type multisets attain the formal minimum bound. This
is only about counts and says nothing about realizability by an HK graph. -/
theorem allowed_minimum (g : ℕ) (hg : g ≤ 1) :
    let p : Packing := ⟨0,0,0,0,0,g,11-g,0,0,0⟩
    p.seats = 66 ∧ p.PositiveGain (6*g) := by
  dsimp [seats, sizeSix, PositiveGain, lowerDeficit]
  omega

end Packing
/-- The ten groups in the abstract roster, with all non-29/30 six-seat
types coalesced. -/
inductive Block where
  | s1 | s2 | s3 | s4 | s5 | t29 | t30 | other6 | s7 | s8
  deriving DecidableEq

namespace Block

def size : Block → ℕ
  | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4 | .s5 => 5
  | .t29 | .t30 | .other6 => 6 | .s7 => 7 | .s8 => 8

def minDeficit : Block → ℕ
  | .s1 => 22 | .s2 => 14 | .s3 => 6 | .s4 => 16 | .s5 => 14
  | .t29 => 6 | .t30 => 0 | .other6 => 12 | .s7 => 14 | .s8 => 16

def histogram (bs : List Block) : Packing :=
  ⟨bs.count .s1, bs.count .s2, bs.count .s3, bs.count .s4, bs.count .s5,
   bs.count .t29, bs.count .t30, bs.count .other6, bs.count .s7, bs.count .s8⟩

theorem histogram_seats (bs : List Block) :
    (histogram bs).seats = (bs.map size).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [histogram, Packing.seats, Packing.sizeSix, size] at ih ⊢ <;> omega

theorem histogram_deficit (bs : List Block) :
    (histogram bs).lowerDeficit = (bs.map minDeficit).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [histogram, Packing.lowerDeficit, minDeficit] at ih ⊢ <;> omega

theorem classify_list (bs : List Block) (k deficit : ℕ)
    (hk : (bs.map size).sum = k) (h₁ : 64 ≤ k) (h₂ : k ≤ 71)
    (hd : (bs.map minDeficit).sum ≤ deficit) (hg : deficit < 144-2*k) :
    k = 66 ∧ bs.count .t29 + bs.count .t30 = 11 ∧ bs.count .t29 ≤ 1 ∧
      ∀ b ∈ bs, b = .t29 ∨ b = .t30 := by
  have hseat := (histogram_seats bs).trans hk
  have hdef := histogram_deficit bs
  obtain ⟨h64, _, hA,hB,hC,hD,hE,hG,hH,hI,hJ,hK⟩ :=
    (histogram bs).classify deficit (hseat ▸ h₁) (hseat ▸ h₂)
      ⟨hdef ▸ hd, hseat ▸ hg⟩
  refine ⟨hseat.symm.trans h64, hK, hJ, fun b hb => ?_⟩
  have hpos := List.count_pos_iff.mpr hb
  cases b <;> simp_all [histogram]

end Block
end EGHKChargePacking
