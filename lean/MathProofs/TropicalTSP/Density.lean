import MathProofs.TropicalTSP.Recurrence
import MathProofs.TropicalTSP.Extract

/-! Contextual support density. We clear factorial denominators.
Only an upper bound on the size of a Cartesian image is needed. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical

variable {V : Type}

/-- A common complementary multiset completes every member. -/
def Inside (P : Family V) (C : Bag V) (F : Family V) (d : ℕ) :=
  ∀ m ∈ F, m.card = d ∧ m + C ∈ P

def Capacity (P : Family V) :=
  ∀ (C : Bag V) (F : Family V) (d : ℕ), Inside P C F d → F.card ≤ (d-1).factorial

def fac (d : ℕ) : ℝ := (d-1).factorial

lemma fac_pos (d : ℕ) : 0 < fac d := by unfold fac; exact_mod_cast Nat.factorial_pos _

def Mass (r : Prices) (d : ℕ) (F : Family V) (z : ℝ) :=
  K r d * F.card ≤ (z+r.c)*fac d

variable (r : Prices) {P F G : Family V} {d p q : ℕ} {z w : ℝ}

lemma Mass.inc (h : Mass r d F z) (hle : z ≤ w) : Mass r d F w :=
  le_trans h (mul_le_mul_of_nonneg_right (add_le_add_left hle _) (fac_pos d).le)

lemma Mass.bound (h : Mass r d F z) (hc : G.card ≤ F.card) : Mass r d G z :=
  le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (K_nonneg r d)) h

lemma Mass.union (a : Mass r d F z) (b : Mass r d G w) :
    Mass r d (F ∪ G) (z+w+r.c) := by
  have h : ((F ∪ G).card : ℝ) ≤ F.card + (G.card : ℝ) := by
    exact_mod_cast card_union_le F G
  unfold Mass at *
  linarith only [a,b,mul_le_mul_of_nonneg_left h (K_nonneg r d)]

lemma weighted_product {x y A B X Y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ X) (hy' : y ≤ Y)
    (ha : u*x ≤ A*X) (hb : v*y ≤ B*Y) (hA : r.c ≤ A) (hB : r.c ≤ B) :
    (u+v+r.b-r.c)*x*y ≤ (A+B+r.b-r.c)*X*Y := by
  have e₁ := mul_nonneg (sub_nonneg.mpr ha) hy
  have e₂ := mul_nonneg (sub_nonneg.mpr hb) hx
  have e₃ := mul_nonneg (sub_nonneg.mpr hA)
    (mul_nonneg (hx.trans hx') (sub_nonneg.mpr hy'))
  have e₄ := mul_nonneg (sub_nonneg.mpr hB)
    (mul_nonneg (hy.trans hy') (sub_nonneg.mpr hx'))
  have e₅ := mul_nonneg r.hc (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
  have e₆ := mul_nonneg r.hb (sub_nonneg.mpr (mul_le_mul hx' hy' hy (hx.trans hx')))
  linarith only [e₁,e₂,e₃,e₄,e₅,e₆]

lemma Mass.product (hp : 0 < p) (hq : 0 < q) (a : Mass r p F z) (b : Mass r q G w)
    (ha : F.card ≤ (p-1).factorial) (hb : G.card ≤ (q-1).factorial)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    Mass r (p+q) (join F G) (z+w+r.b) := by
  have hf : fac (p+q) = (J (p+q) p : ℝ) * fac p * fac q := by
    unfold fac
    exact_mod_cast (inverseDensity p q (by omega) (by omega)).symm
  have he := split_le r (d := p+q) (p := p) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at he
  have ht := weighted_product r (u := K r p) (v := K r q)
    (x := F.card) (y := G.card) (X := fac p) (Y := fac q) (A := z+r.c) (B := w+r.c)
    (by positivity) (by positivity) (by unfold fac; exact_mod_cast ha)
    (by unfold fac; exact_mod_cast hb) a b (by linarith) (by linarith)
  unfold Mass
  rw [hf]
  have hj : ((join F G).card : ℝ) ≤ (F.card : ℝ) * G.card := by exact_mod_cast join_bound F G
  apply le_trans (mul_le_mul_of_nonneg_left hj (K_nonneg r _))
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (J (p+q) p) (α := ℝ))]

namespace Tree

theorem subtree (cap : Capacity P) (k : ℝ) (f : Tree V) (C : Bag V) (d : ℕ)
    (h : Inside P C (f.live k) d) (hd : 0 < d) :
    Mass r d (f.live k) (f.cost r) := by
  induction f generalizing C d with
  | var e he =>
    have h1 := (h {e} (by simp [live])).1
    simp only [Multiset.card_singleton] at h1
    subst d
    simp [Mass,fac,live,cost]
  | const u =>
    have h0 := (h 0 (by simp [live])).1
    simp at h0
    omega
  | best a b ha hb =>
    rw [live] at h ⊢
    rw [cost]
    split at h
    next hl =>
      rw [ite_eq_left hl]
      exact Mass.inc r (ha C d h hd) (by linarith [cost_nonneg r b,r.hc])
    next hl =>
      rw [ite_eq_right hl]
      split at h
      next hr =>
        rw [ite_eq_left hr]
        exact Mass.inc r (hb C d h hd) (by linarith [cost_nonneg r a,r.hc])
      next hr =>
        rw [ite_eq_right hr]
        apply Mass.union r
        · exact ha C d (fun m hm => h m (mem_union_left _ hm)) hd
        · exact hb C d (fun m hm => h m (mem_union_right _ hm)) hd
  | plus a b ha hb =>
    rw [live] at h ⊢
    rw [cost]
    obtain ⟨x,hx⟩ := active k a
    obtain ⟨y,hy⟩ := active k b
    have both (u) (hu : u ∈ a.live k) (v) (hv : v ∈ b.live k) :=
      h (u+v) (mem_join.mpr ⟨u,hu,v,hv,rfl⟩)
    have eq := (both x hx y hy).1
    rw [Multiset.card_add] at eq
    have A : Inside P (y+C) (a.live k) x.card := by
      intro u hu
      obtain ⟨e,hc⟩ := both u hu y hy
      rw [Multiset.card_add] at e
      exact ⟨by omega,by rwa [← add_assoc]⟩
    have B : Inside P (x+C) (b.live k) y.card := by
      intro v hv
      obtain ⟨e,hc⟩ := both x hx v hv
      rw [Multiset.card_add] at e
      exact ⟨by omega,by rwa [← add_assoc,add_comm v]⟩
    by_cases hx0 : x.card = 0
    · have hz : (join (a.live k) (b.live k)).card ≤ (b.live k).card :=
        (join_bound _ _).trans (by
          have ht := cap _ _ _ A
          rw [hx0] at ht
          simpa using Nat.mul_le_mul_right (b.live k).card ht)
      have e : y.card = d := by omega
      rw [e] at B
      exact Mass.inc r (Mass.bound r (hb _ _ B hd) hz) (by linarith [cost_nonneg r a,r.hb])
    by_cases hy0 : y.card = 0
    · have hz : (join (a.live k) (b.live k)).card ≤ (a.live k).card :=
        (join_bound _ _).trans (by
          have ht := cap _ _ _ B
          rw [hy0] at ht
          simpa using Nat.mul_le_mul_left (a.live k).card ht)
      have e : x.card = d := by omega
      rw [e] at A
      exact Mass.inc r (Mass.bound r (ha _ _ A hd) hz) (by linarith [cost_nonneg r b,r.hb])
    rw [← eq]
    exact Mass.product r (by omega) (by omega) (ha _ _ A (by omega)) (hb _ _ B (by omega))
      (cap _ _ _ A) (cap _ _ _ B) (cost_nonneg ..) (cost_nonneg ..)

theorem lower (cap : Capacity P) (hp : UniformSize P d) (hc : P.card = (d-1).factorial)
    (hd : 0 < d) {k : ℝ} {f : Tree V} (h : Tests k f P) :
    K r d - r.c ≤ f.cost r := by
  have he := extract hp h
  have sub : Inside P 0 (f.live (k+1)) d := by
    rw [he]
    exact fun m hm => ⟨(hp m hm).1,by simpa using hm⟩
  have hm := subtree r cap _ _ _ _ sub hd
  unfold Mass at hm
  rw [he,hc] at hm
  exact sub_le_iff_le_add.mpr (le_of_mul_le_mul_right hm (fac_pos d))

end Tree
end TSP
