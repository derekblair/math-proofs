import Tile7
open Finset
namespace ThreeColLower

def PhiFree (q : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ d∈A, a+q*b=c+q*d → a=c ∧ b=d

def fiber (q : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  A.filter (fun a => a%q=r)

theorem fiber_inj (q : ℕ) (_hq : 0<q) (A : Finset ℕ) (hfree : PhiFree q A) (r : ℕ) :
    Set.InjOn (fun p : ℕ×ℕ => p.1/q+p.2) ↑((fiber q A r) ×ˢ A) := by
  intro p hp t ht he
  rcases mem_product.mp hp with ⟨hp1,hp2⟩
  rcases mem_product.mp ht with ⟨ht1,ht2⟩
  rcases mem_filter.mp hp1 with ⟨hp1,hrp⟩
  rcases mem_filter.mp ht1 with ⟨ht1,hrt⟩
  have ep := Nat.mod_add_div p.1 q
  have et := Nat.mod_add_div t.1 q
  rw [hrp] at ep
  rw [hrt] at et
  change p.1/q+p.2=t.1/q+t.2 at he
  have eq : p.1+q*p.2=t.1+q*t.2 := by
    calc p.1+q*p.2 = r+q*(p.1/q+p.2) := by rw [Nat.mul_add]; omega
         _ = r+q*(t.1/q+t.2) := by rw [he]
         _ = t.1+q*t.2 := by rw [Nat.mul_add]; omega
  have h := hfree p.1 hp1 p.2 hp2 t.1 ht1 t.2 ht2 eq
  exact Prod.ext h.1 h.2

theorem fiber_le (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
  (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-8)
  (hfree : PhiFree q A) (r : ℕ) : (fiber q A r).card≤3 := by
  let S := ((fiber q A r) ×ˢ A).image (fun p : ℕ×ℕ => p.1/q+p.2)
  have hS : S.card=(fiber q A r).card*(3*q) := by
    rw [show S.card=((fiber q A r) ×ˢ A).card from card_image_of_injOn (fiber_inj q (by omega) A hfree r),card_product,hcard]
  have hsub : S ⊆ range (9*q+1) := by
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

theorem fiber_exact (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
  (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-8)
  (hfree : PhiFree q A) (r : ℕ) (hr : r<q) : (fiber q A r).card=3 := by
  have hle := fiber_le q hq A hcard hbound hfree
  have hs : A.card = ∑ j ∈ range q, (fiber q A j).card :=
    card_eq_sum_card_fiberwise (f:=fun a => a%q) (s:=A) (t:=range q)
      (fun a _ => mem_range.mpr (Nat.mod_lt a (by omega)))
  by_contra hne
  have hlr := hle r
  have hlt := sum_lt_sum (s:=range q) (f:=fun j => (fiber q A j).card)
    (g:=fun _ => 3) (fun j _ => hle j) ⟨r,mem_range.mpr hr,by omega⟩
  simp at hlt
  omega

theorem no_small_span (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
    (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-8) (hfree : PhiFree q A) : False := by
  let C := fiber q A (q-1)
  let B := C.image (fun a => a/q)
  have hC : C.card=3 := fiber_exact q hq A hcard hbound hfree (q-1) (by omega)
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
  let S := (A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2)
  have hS : S=range (9*q) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      rcases mem_image.mp ha with ⟨p,hp,rfl⟩
      rcases mem_product.mp hp with ⟨hp1,hp2⟩
      exact mem_range.mpr (by have h1 := hbound p.1 hp1; have h2 := hBbound p.2 hp2; omega)
    · rw [card_range,show S.card=(A ×ˢ B).card from card_image_of_injOn hinj,card_product,hcard,hB]
      omega
  have hc (n : ℕ) (hn : n<9*q) : ∃ a∈A, ∃ b∈B, a+b=n := by
    have hm : n∈S := by rw [hS]; exact mem_range.mpr hn
    rcases mem_image.mp hm with ⟨p,hp,he⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    exact ⟨p.1,h1,p.2,h2,he⟩
  have h0 : 0∈B := by
    rcases hc 0 (by omega) with ⟨a,ha,b,hb,h⟩
    rwa [show b=0 by omega] at hb
  have h7 : 7∈B := by
    rcases hc (9*q-1) (by omega) with ⟨a,ha,b,hb,h⟩
    have h1 := hbound a ha
    have h2 := hBbound b hb
    rwa [show b=7 by omega] at hb
  have hbex : ∃ b∈B,b≠0 ∧ b≠7 := by
    by_contra hn
    push Not at hn
    have hsub : B⊆({0,7}:Finset ℕ) := by
      intro a ha
      have hh := hn a ha
      by_cases h : a=0
      · simp [h]
      · simp [hh h]
    have hh := card_le_card hsub
    rw [hB] at hh
    norm_num at hh
  obtain ⟨b,hb,hb0,hb7⟩ := hbex
  have hb' : 1≤b ∧ b≤6 := by have hh := hBbound b hb; omega
  have he : B={0,b,7} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with h|h|h <;> subst a <;> assumption
    · rw [hB]
      have h07 : (0:ℕ)≠7 := by decide
      have h0b : (0:ℕ)≠b := Ne.symm hb0
      simp [h07,h0b,hb7]
  apply no_tile7 A b hb'
  · intro n hn
    rw [←he]
    exact hc n (by omega)
  · intro a ha c hc d hd e he' h
    rw [←he] at hc he'
    have hh := hinj (show (a,c) ∈ A ×ˢ B by exact mem_product.mpr ⟨ha,hc⟩)
      (show (d,e) ∈ A ×ˢ B by exact mem_product.mpr ⟨hd,he'⟩) h
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

end ThreeColLower
#print axioms ThreeColLower.fiber_inj
#print axioms ThreeColLower.fiber_le
#print axioms ThreeColLower.fiber_exact
#print axioms ThreeColLower.no_small_span
