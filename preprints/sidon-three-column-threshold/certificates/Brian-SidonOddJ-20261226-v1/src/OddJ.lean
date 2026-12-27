import Rigidity
open Finset
namespace ThreeColLower

theorem mul_balance (J q : ℕ) (hq : 0<q) :
    J*J*q = J*J*(q-1)+J*J := by
  calc
    J*J*q=J*J*((q-1)+1) := congrArg (fun x => J*J*x) (by omega)
    _=J*J*(q-1)+J*J := by ring

theorem generalized_fiber_le (J q : ℕ) (hJ : 3≤J) (hq : 0<q) (A : Finset ℕ)
    (hcard : A.card=J*q) (hbound : ∀ a∈A,a≤J*J*(q-1)+1)
    (hfree : PhiFree q A) (r : ℕ) : (fiber q A r).card≤J := by
  have hT : 9≤J*J := Nat.mul_le_mul hJ hJ
  have hN := mul_balance J q hq
  let S := ((fiber q A r) ×ˢ A).image (fun p : ℕ×ℕ => p.1/q+p.2)
  have hS : S.card = (fiber q A r).card*(J*q) := by
    rw [show S.card=((fiber q A r) ×ˢ A).card from card_image_of_injOn (fiber_inj q hq A hfree r), card_product,hcard]
  have hsub : S⊆range (J*J*q+1) := by
    intro a ha
    rcases mem_image.mp ha with ⟨p,hp,rfl⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    have hx := hbound p.1 (mem_filter.mp h1).1
    have hy := hbound p.2 h2
    have hdiv : p.1/q<J*J := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    exact mem_range.mpr (by omega)
  have hle := card_le_card hsub
  rw [card_range,hS] at hle
  by_contra hh
  have hm := Nat.mul_le_mul_right (J*q) (show J+1≤(fiber q A r).card by omega)
  have he : (J+1)*(J*q)=J*J*q+J*q := by ring
  rw [he] at hm
  have hp : 3≤J*q := Nat.mul_le_mul hJ (show 1≤q by omega)
  omega

theorem generalized_fiber_exact (J q : ℕ) (hJ : 3≤J) (hq : 0<q) (A : Finset ℕ)
    (hcard : A.card=J*q) (hbound : ∀ a∈A,a≤J*J*(q-1)+1)
    (hfree : PhiFree q A) (r : ℕ) (hr : r<q) : (fiber q A r).card=J := by
  have hle := generalized_fiber_le J q hJ hq A hcard hbound hfree
  have hs : A.card=∑ j ∈ range q,(fiber q A j).card :=
    card_eq_sum_card_fiberwise (f:=fun a=>a%q) (s:=A) (t:=range q)
      (fun a _ => mem_range.mpr (Nat.mod_lt a hq))
  by_contra hn
  have hlt := sum_lt_sum (s:=range q) (f:=fun j => (fiber q A j).card)
    (g:=fun _ => J) (fun j _ => hle j) ⟨r,mem_range.mpr hr,by have hh := hle r; omega⟩
  simp [Nat.mul_comm] at hlt
  omega

theorem generalized_last_tile (J q : ℕ) (hJ : 3≤J) (hq : 0<q) (A : Finset ℕ)
    (hcard : A.card=J*q) (hbound : ∀ a∈A,a≤J*J*(q-1)+1)
    (hfree : PhiFree q A) :
    ∃ B : Finset ℕ, B.card=J ∧ (∀ b∈B,b≤J*J-2) ∧ 0∈B ∧ J*J-2∈B ∧
    Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B) ∧
    (A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2)=range (J*J*q) := by
  have hT : 9≤J*J := Nat.mul_le_mul hJ hJ
  have hN := mul_balance J q hq
  let C := fiber q A (q-1)
  let B := C.image (fun a=>a/q)
  have hC : C.card=J := generalized_fiber_exact J q hJ hq A hcard hbound hfree (q-1) (by omega)
  have hCbound (x : ℕ) (hx : x∈C) : x/q≤J*J-2 := by
    have ha := hbound x (mem_filter.mp hx).1
    have hr := (mem_filter.mp hx).2
    have he := Nat.mod_add_div x q
    rw [hr] at he
    by_contra hn
    have hm := Nat.mul_le_mul_left q (show J*J-1≤x/q by omega)
    have he' : q*(J*J-1)+q=J*J*q := by
      calc
        q*(J*J-1)+q=q*((J*J-1)+1) := by ring
        _=q*(J*J) := by rw [show J*J-1+1=J*J by omega]
        _=J*J*q := by ring
    omega
  have hB : B.card=J := by
    rw [show B.card=C.card from card_image_of_injOn (by
      intro a ha b hb he
      have h1 := Nat.mod_add_div a q
      have h2 := Nat.mod_add_div b q
      rw [(mem_filter.mp ha).2] at h1
      rw [(mem_filter.mp hb).2] at h2
      change a/q=b/q at he
      rw [he] at h1
      omega),hC]
  have hBbound (x : ℕ) (hx : x∈B) : x≤J*J-2 := by
    rcases mem_image.mp hx with ⟨a,ha,rfl⟩
    exact hCbound a ha
  have hinj : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B) := by
    intro p hp t ht he
    rcases mem_product.mp hp with ⟨hp1,hp2⟩
    rcases mem_product.mp ht with ⟨ht1,ht2⟩
    rcases mem_image.mp hp2 with ⟨x,hx,hxp⟩
    rcases mem_image.mp ht2 with ⟨y,hy,hyt⟩
    have hxy := fiber_inj q hq A hfree (q-1)
      (show (x,p.1)∈C ×ˢ A by exact mem_product.mpr ⟨hx,hp1⟩)
      (show (y,t.1)∈C ×ˢ A by exact mem_product.mpr ⟨hy,ht1⟩)
      (show x/q+p.1=y/q+t.1 by change p.1+p.2=t.1+t.2 at he; rw [hxp,hyt]; omega)
    have h1 := congrArg Prod.fst hxy
    change x=y at h1
    exact Prod.ext (congrArg Prod.snd hxy) (by rw [←hxp,←hyt,h1])
  let S := (A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2)
  have hS : S=range (J*J*q) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      rcases mem_image.mp ha with ⟨p,hp,rfl⟩
      rcases mem_product.mp hp with ⟨hp1,hp2⟩
      exact mem_range.mpr (by have h1 := hbound p.1 hp1; have h2 := hBbound p.2 hp2; omega)
    · rw [card_range,show S.card=(A ×ˢ B).card from card_image_of_injOn hinj,card_product,hcard,hB]
      exact le_of_eq (by ring)
  have hc (n : ℕ) (hn : n<J*J*q) : ∃ a∈A, ∃ b∈B, a+b=n := by
    have hm : n∈S := by rw [hS]; exact mem_range.mpr hn
    rcases mem_image.mp hm with ⟨p,hp,he⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    exact ⟨p.1,h1,p.2,h2,he⟩
  have hn : 0<J*J*q := by positivity
  have h0 : 0∈B := by
    rcases hc 0 hn with ⟨a,ha,b,hb,h⟩
    rwa [show b=0 by omega] at hb
  have hmax : J*J-2∈B := by
    rcases hc (J*J*q-1) (by omega) with ⟨a,ha,b,hb,h⟩
    have h1 := hbound a ha
    have h2 := hBbound b hb
    rwa [show b=J*J-2 by omega] at hb
  exact ⟨B,hB,hBbound,h0,hmax,hinj,hS⟩
end ThreeColLower
#print axioms ThreeColLower.mul_balance
#print axioms ThreeColLower.generalized_fiber_le
#print axioms ThreeColLower.generalized_fiber_exact
#print axioms ThreeColLower.generalized_last_tile
