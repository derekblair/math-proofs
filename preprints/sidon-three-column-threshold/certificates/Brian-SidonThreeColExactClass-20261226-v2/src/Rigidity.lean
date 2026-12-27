import OneHole
open Finset
namespace ThreeColLower

theorem tile_pattern_at_bound (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
    (hcard : A.card=3*q) (hbound : ∀ a∈A,a≤9*q-7) (hfree : PhiFree q A) :
    ∀ n, n<9*q → indicator A n=(if n%9<3 then 1 else 0) := by
  obtain ⟨B,hB,hBbound,hi⟩ := near_tile q hq A hcard hbound hfree
  have hne : B.Nonempty := card_pos.mp (by omega)
  let l := B.min' hne
  let u := B.max' hne
  have hl : l∈B := min'_mem _ _
  have hu : u∈B := max'_mem _ _
  have hbl (x : ℕ) (hx : x∈B) : l≤x := min'_le _ _ hx
  have hbu (x : ℕ) (hx : x∈B) : x≤u := le_max' _ _ hx
  have hul := hBbound u hu
  have hex : ∃ b∈B,b≠l ∧ b≠u := by
    by_contra hn
    push Not at hn
    have hsub : B⊆({l,u}:Finset ℕ) := by
      intro x hx
      by_cases he : x=l
      · simp [he]
      · simp [hn x hx he]
    have hc := card_le_card hsub
    rw [hB] at hc
    have h2 : ({l,u}:Finset ℕ).card≤2 := by
      by_cases he : l=u
      · simp [he]
      · simp [he]
    omega
  obtain ⟨b,hb,hbl',hbu'⟩ := hex
  have hlt : l<b := by have h := hbl b hb; omega
  have hgt : b<u := by have h := hbu b hb; omega
  let e := b-l
  let d := u-l
  have hed : 0<e ∧ e<d := by dsimp [e,d]; omega
  have hdu : d≤7 := by dsimp [d]; omega
  let C : Finset ℕ := {0,e,d}
  have hCcard : C.card=3 := by
    have h0e : (0:ℕ)≠e := by omega
    have h0d : (0:ℕ)≠d := by omega
    have hed' : e≠d := by omega
    simp [C,h0e,h0d,hed']
  have hCB (c : ℕ) (hc : c∈C) : c+l∈B := by
    simp [C] at hc
    rcases hc with h|h|h
    · simpa [h] using hl
    · rwa [show c+l=b by rw [h]; dsimp [e]; omega]
    · rwa [show c+l=u by rw [h]; dsimp [d]; omega]
  have hCd (c : ℕ) (hc : c∈C) : c≤d := by
    simp [C] at hc
    rcases hc with h|h|h <;> omega
  have uniq : ∀ a∈A, ∀ c∈C, ∀ a'∈A, ∀ c'∈C,
    a+c=a'+c' → a=a' ∧ c=c' := by
    intro a ha c hc a' ha' c' hc' he
    have hh := hi (show (a,c+l)∈A ×ˢ B by exact mem_product.mpr ⟨ha,hCB c hc⟩)
       (show (a',c'+l)∈A ×ˢ B by exact mem_product.mpr ⟨ha',hCB c' hc'⟩)
       (show a+(c+l)=a'+(c'+l) by omega)
    have h1 : a=a' := congrArg Prod.fst hh
    have h2 : c+l=c'+l := congrArg Prod.snd hh
    exact ⟨h1,by omega⟩
  let S := (A ×ˢ C).image (fun p : ℕ×ℕ => p.1+p.2)
  have hsize : S.card=9*q := by
    have hi' : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ C) := by
      intro p hp t ht he
      rcases mem_product.mp hp with ⟨hp1,hp2⟩
      rcases mem_product.mp ht with ⟨ht1,ht2⟩
      have hh := uniq p.1 hp1 p.2 hp2 t.1 ht1 t.2 ht2 he
      exact Prod.ext hh.1 hh.2
    rw [show S.card=(A ×ˢ C).card from card_image_of_injOn hi',card_product,hcard,hCcard]
    omega
  have hsub : S⊆range (9*q-7+d+1) := by
    intro a ha
    rcases mem_image.mp ha with ⟨p,hp,rfl⟩
    rcases mem_product.mp hp with ⟨h1,h2⟩
    exact mem_range.mpr (by have h := hbound _ h1; have h' := hCd _ h2; omega)
  have hd6 : 6≤d := by
    have hh := card_le_card hsub
    rw [hsize,card_range] at hh
    omega
  rcases lt_or_eq_of_le hdu with hd|hd
  · have hd' : d=6 := by omega
    have hS : S=range (9*q) := by
      apply eq_of_subset_of_card_le
      · have hh : 9*q-7+d+1=9*q := by omega
        rwa [hh] at hsub
      · rw [card_range,hsize]
    have hcover (n : ℕ) (hn : n<9*q) : ∃ a∈A, ∃ c∈C, a+c=n := by
      have hm : n∈S := by rw [hS]; exact mem_range.mpr hn
      rcases mem_image.mp hm with ⟨p,hp,he⟩
      rcases mem_product.mp hp with ⟨h1,h2⟩
      exact ⟨p.1,h1,p.2,h2,he⟩
    have heqn (n : ℕ) (hn : n<9*q) : term A n 0+term A n e+term A n 6=1 := by
      have h := equation_of_cover A e d n hed (hcover n hn) uniq
      simpa [hd'] using h
    have he3 : e=3 := tile6_middle A e (by omega) (fun n hn => heqn n (by omega))
    exact tile6_pattern A (9*q) (by omega) (by simpa [he3] using heqn)
  · have h := no_onehole7 A (9*q-7) e (by omega) (by omega)
        (by rw [hcard]; omega) hbound (by simpa [C,hd] using uniq)
    exact False.elim h

theorem finite_nine_only : ∀ r : Fin 9,
    (∀ p t : Fin 3×Fin 3, smallResidue r.val p=smallResidue r.val t → p=t) →
    r.val=3 ∨ r.val=6 := by decide

theorem residue_only (q : ℕ) (hq : 7≤q) (A : Finset ℕ)
  (hfree : PhiFree q A)
  (hpat : ∀ n, n<9*q → indicator A n=(if n%9<3 then 1 else 0)) :
    q%9=3 ∨ q%9=6 := by
  have hmem (n : ℕ) (hn : n<9*q) (hm : n%9<3) : n∈A := by
    have h := hpat n hn
    simp [indicator,hm] at h
    by_contra hno
    simp [hno] at h
  let r : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  apply finite_nine_only r
  intro p t h
  let L := p.1.val+q*p.2.val
  let R := t.1.val+q*t.2.val
  have hm (z : Fin 3×Fin 3) :
      (z.1.val+q*z.2.val)%9=(z.1.val+(q%9)*z.2.val)%9 := by
    rw [Nat.add_mod,Nat.mul_mod q z.2.val]
    simp [Nat.add_mod,Nat.mul_mod]
  have hr : L%9=R%9 := by dsimp [L,R]; rw [hm,hm]; exact h
  have hL : L≤2+2*q := by
    have h1 := p.1.isLt
    have h2 := Nat.mul_le_mul_left q (show p.2.val≤2 by have hh:=p.2.isLt; omega)
    dsimp [L]; omega
  have hR : R≤2+2*q := by
    have h1 := t.1.isLt
    have h2 := Nat.mul_le_mul_left q (show t.2.val≤2 by have hh:=t.2.isLt; omega)
    dsimp [R]; omega
  have hj : L/9<q := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  have hk : R/9<q := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  let a := p.1.val+9*(R/9)
  let c := t.1.val+9*(L/9)
  have hpa := p.1.isLt
  have hpb := p.2.isLt
  have hta := t.1.isLt
  have htb := t.2.isLt
  have ha : a∈A := hmem a (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hc : c∈A := hmem c (by dsimp [c]; omega) (by dsimp [c]; omega)
  have hb : p.2.val∈A := hmem _ (by omega) (by omega)
  have hd : t.2.val∈A := hmem _ (by omega) (by omega)
  have h1 := Nat.mod_add_div L 9
  have h2 := Nat.mod_add_div R 9
  have he : L+9*(R/9)=R+9*(L/9) := by omega
  have hh := hfree a ha p.2.val hb c hc t.2.val hd (by dsimp [a,c]; dsimp [L,R] at he; omega)
  have hpa' : p.1.val=t.1.val := by have h := hh.1; dsimp [a,c] at h; omega
  exact Prod.ext (Fin.ext hpa') (Fin.ext hh.2)

theorem sharp_iff (q : ℕ) (hq : 7≤q) :
  (∃ A : Finset ℕ, A.card=3*q ∧ (∀ a∈A,a≤9*q-7) ∧ PhiFree q A) ↔
   (q%9=3 ∨ q%9=6) := by
  constructor
  · rintro ⟨A,hcard,hbound,hfree⟩
    exact residue_only q hq A hfree (tile_pattern_at_bound q hq A hcard hbound hfree)
  · exact upper9 q (by omega)

end ThreeColLower
#print axioms ThreeColLower.tile_pattern_at_bound
#print axioms ThreeColLower.finite_nine_only
#print axioms ThreeColLower.residue_only
#print axioms ThreeColLower.sharp_iff
