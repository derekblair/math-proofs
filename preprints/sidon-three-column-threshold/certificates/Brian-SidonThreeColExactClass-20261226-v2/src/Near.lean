import Exact
open Finset
namespace ThreeColLower
theorem fiber_le7 (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
  (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-7)
  (hfree : PhiFree q A) (r : ℕ) : (fiber q A r).card≤3 := by
  let S := ((fiber q A r) ×ˢ A).image (fun p : ℕ×ℕ => p.1/q+p.2)
  have hS : S.card=(fiber q A r).card*(3*q) := by
    rw [show S.card=((fiber q A r) ×ˢ A).card from card_image_of_injOn (fiber_inj q (by omega) A hfree r),card_product,hcard]
  have hsub : S ⊆ range (9*q+2) := by
    intro a ha
    rcases mem_image.mp ha with ⟨p,hp,rfl⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    have hx := hbound p.1 (mem_filter.mp h1).1
    have hy := hbound p.2 h2
    have hdiv : p.1/q<9 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    exact mem_range.mpr (by omega)
  have hle := card_le_card hsub
  rw [card_range,hS] at hle
  by_contra hh
  have hm := Nat.mul_le_mul_right (3*q) (show 4≤(fiber q A r).card by omega)
  omega

theorem fiber_exact7 (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
  (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-7)
  (hfree : PhiFree q A) (r : ℕ) (hr : r<q) : (fiber q A r).card=3 := by
  have hle := fiber_le7 q hq A hcard hbound hfree
  have hs : A.card = ∑ j ∈ range q, (fiber q A j).card :=
    card_eq_sum_card_fiberwise (f:=fun a => a%q) (s:=A) (t:=range q)
      (fun a _ => mem_range.mpr (Nat.mod_lt a (by omega)))
  by_contra hne
  have hlr := hle r
  have hlt := sum_lt_sum (s:=range q) (f:=fun j => (fiber q A j).card)
    (g:=fun _ => 3) (fun j _ => hle j) ⟨r,mem_range.mpr hr,by omega⟩
  simp at hlt
  omega

theorem near_tile (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
    (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-7) (hfree : PhiFree q A) : ∃ B : Finset ℕ, B.card=3 ∧ (∀ b∈B,b≤7) ∧ Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B) := by
  let C := fiber q A (q-1)
  let B := C.image (fun a => a/q)
  have hC : C.card=3 := fiber_exact7 q hq A hcard hbound hfree (q-1) (by omega)
  have hCbound (x : ℕ) (hx : x∈C) : x/q≤7 := by
    have ha := hbound x (mem_filter.mp hx).1
    have hr := (mem_filter.mp hx).2
    have he := Nat.mod_add_div x q
    rw [hr] at he
    by_contra hn
    have hm := Nat.mul_le_mul_left q (show 8≤x/q by omega)
    omega
  have hB : B.card=3 := by
    rw [show B.card = C.card from card_image_of_injOn (by
      intro a ha b hb he
      have h1 := Nat.mod_add_div a q
      have h2 := Nat.mod_add_div b q
      rw [(mem_filter.mp ha).2] at h1
      rw [(mem_filter.mp hb).2] at h2
      change a/q=b/q at he
      rw [he] at h1
      omega),hC]
  have hBbound (x : ℕ) (hx : x∈B) : x≤7 := by
    rcases mem_image.mp hx with ⟨a,ha,rfl⟩
    exact hCbound a ha
  have hinj : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B) := by
    intro p hp t ht he
    rcases mem_product.mp hp with ⟨hp1,hp2⟩
    rcases mem_product.mp ht with ⟨ht1,ht2⟩
    rcases mem_image.mp hp2 with ⟨x,hx,hxp⟩
    rcases mem_image.mp ht2 with ⟨y,hy,hyt⟩
    have hxy := fiber_inj q (by omega) A hfree (q-1)
      (show (x,p.1)∈C ×ˢ A by exact mem_product.mpr ⟨hx,hp1⟩)
      (show (y,t.1)∈C ×ˢ A by exact mem_product.mpr ⟨hy,ht1⟩)
      (show x/q+p.1=y/q+t.1 by change p.1+p.2=t.1+t.2 at he; rw [hxp,hyt]; omega)
    have hyx := congrArg Prod.fst hxy
    change x=y at hyx
    have hpt := congrArg Prod.snd hxy
    exact Prod.ext hpt (by rw [←hxp,←hyt,hyx])
  exact ⟨B,hB,hBbound,hinj⟩
end ThreeColLower
#print axioms ThreeColLower.fiber_le7
#print axioms ThreeColLower.fiber_exact7
#print axioms ThreeColLower.near_tile
