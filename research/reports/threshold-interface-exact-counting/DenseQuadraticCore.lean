import Mathlib

namespace DenseQuadratic

section RankGap
variable {V : Type*} [AddCommGroup V]
variable (H : AddSubgroup V) (rnk : V → ℕ) (R : ℕ)
variable (hzero : rnk 0=0)
variable (hneg : ∀ a, rnk (-a)=rnk a)
variable (htri : ∀ a b, rnk (a+b) ≤ rnk a+rnk b)
variable (hR : 0<R)
variable (hsep : ∀ h∈H, h≠0 → 3*R≤rnk h)
variable (hcover : ∀ x : V, ∃ h∈H, rnk (x-h)<R)

include hneg htri hsep in
theorem unique_low_rep (x h₁ h₂ : V) (h1 : h₁∈H) (h2 : h₂∈H)
    (hlo1 : rnk (x-h₁)<R) (hlo2 : rnk (x-h₂)<R) :
    h₁=h₂ := by
  by_contra hn
  have hmem : h₁-h₂∈H := H.sub_mem h1 h2
  have hnon : h₁-h₂≠0 := sub_ne_zero.mpr hn
  have hb := hsep _ hmem hnon
  have he : h₁-h₂=(x-h₂)+(-(x-h₁)) := by abel
  rw [he] at hb
  have hsum := htri (x-h₂) (-(x-h₁))
  rw [hneg] at hsum
  omega

include hneg htri hsep hcover in
theorem low_add_closed {a b : V} (ha : rnk a<R) (hb : rnk b<R) :
    rnk (a+b)<R := by
  obtain ⟨h,hh,hlo⟩ := hcover (a+b)
  have he : h=(a+b)+(-(a+b-h)) := by abel
  have hsum := htri (a+b) (-(a+b-h))
  rw [hneg,←he] at hsum
  have hab := htri a b
  by_cases hz : h=0
  · simpa [hz] using hlo
  · have hs := hsep h hh hz
    omega

include hzero hneg htri hR hsep hcover in
def low_subgroup : AddSubgroup V where
  carrier := {x | rnk x<R}
  zero_mem' := by change rnk 0<R; omega
  add_mem' := fun ha hb => low_add_closed H rnk R hneg htri hsep hcover ha hb
  neg_mem' := by
    intro a ha
    change rnk (-a)<R
    rw [hneg]
    exact ha

include hsep in
theorem intersection_zero (x : V) (hx : x∈H) (hlo : rnk x<R) : x=0 := by
  by_contra hz
  have hb := hsep x hx hz
  omega

include hcover in
theorem split_repr (x : V) :
    ∃ h∈H, ∃ l : V, rnk l<R ∧ x=h+l := by
  obtain ⟨h,hh,hl⟩ := hcover x
  refine ⟨h,hh,x-h,hl,?_⟩
  abel
end RankGap

section SparseSupport
variable {α : Type*} [DecidableEq α]
theorem sparse_witness (F : Finset (Finset α)) (hF : F.Nonempty) (d : ℕ)
    (hd : ∀ S∈F, S.card≤d) :
    ∃ A∈F, A.card≤d ∧ F.filter (fun S => S⊆A)={A} := by
  classical
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image F (fun S => S.card) hF
  refine ⟨A,hA,hd A hA,?_⟩
  ext S
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · intro ⟨hS,hsub⟩
    exact Finset.eq_of_subset_of_card_le hsub (hmin S hS)
  · intro h
    subst S
    exact ⟨hA,Finset.Subset.refl _⟩
end SparseSupport

theorem dyadic_bound (t h : ℕ) (hh : t+1≤h) :
    (1:ℚ)/(2^h) + 1/(2^(t+2)) < 1/(2^t) := by
  have hpow : (2:ℚ)^(t+1) ≤ 2^h := pow_le_pow_right₀ (by norm_num) hh
  have hp1 : 0<(2:ℚ)^(t+1) := by positivity
  have hp2 : 0<(2:ℚ)^h := by positivity
  have hrec : 1/(2:ℚ)^h ≤ 1/(2:ℚ)^(t+1) :=
    one_div_le_one_div_of_le hp1 hpow
  have ht : 0<(2:ℚ)^t := by positivity
  rw [show t+2=t+1+1 by omega, pow_succ, pow_succ]
  have h0 : 1/((2:ℚ)^t*2*2) + 1/((2:ℚ)^t*2) < 1/(2:ℚ)^t := by
    field_simp
    linarith
  rw [pow_succ] at hrec
  linarith

#print axioms unique_low_rep
#print axioms low_add_closed
#print axioms sparse_witness
#print axioms dyadic_bound

section AffineSlice
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
variable (q : V → W) (B : V → V → W)
variable (hpolar : ∀ x y, q (x+y)=q x+q y-q 0+B x y)
variable (hBadd : ∀ x y z, B (x+y) z=B x z+B y z)
include hpolar hBadd in
theorem affine_slice (o x y : V) (hxy : B x y=0) :
    q (o+(x+y))-q o=(q (o+x)-q o)+(q (o+y)-q o) := by
  rw [← add_assoc,hpolar (o+x) y,hpolar o x,hpolar o y,hBadd,hxy]
  abel
end AffineSlice

def sign (b : Bool) : ℤ := if b then -1 else 1
theorem pair_gauss : ∀ a b c : Bool,
    (∑ x : Bool, ∑ y : Bool, sign (c ^^ (x && y) ^^ (x && a) ^^ (y && b))) =
      2*sign (c ^^ (a && b)) := by decide

section DensityGate
variable {α : Type*} [DecidableEq α] [Fintype α]
theorem gated_card (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun p : Bool × α => p.1=false ∨ P p.2)).card =
      Fintype.card α + (Finset.univ.filter P).card := by
  classical
  let F := (Finset.univ : Finset α).image (fun x => (false,x))
  let T := (Finset.univ.filter P).image (fun x => (true,x))
  have hF : F.card=Fintype.card α := by
    unfold F
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y h
      exact congrArg Prod.snd h
  have hT : T.card=(Finset.univ.filter P).card := by
    unfold T
    rw [Finset.card_image_of_injective]
    intro x y h
    exact congrArg Prod.snd h
  have hd : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hp
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hq
    have h : (false : Bool)=true := congrArg Prod.fst (hx.trans hy.symm)
    contradiction
  have he : Finset.univ.filter (fun p : Bool × α => p.1=false ∨ P p.2)=F∪T := by
    ext p
    rcases p with ⟨b,x⟩
    cases b <;> simp [F,T]
  rw [he,Finset.card_union_of_disjoint hd,hF,hT]
end DensityGate
#print axioms affine_slice
#print axioms pair_gauss
#print axioms gated_card

end DenseQuadratic