import ThreeColBase
open Finset
namespace ThreeCol

def digit (q : ℕ) (b : ℤ) (p : Fin q × Fin 3) : ℤ :=
  3*(p.1.val : ℤ)+b*(p.2.val : ℤ)

theorem digitWord_inj (q : ℕ) (b : ℤ) (hq : 3≤q) (hb : 0<b)
    (hcop : b%3=1 ∨ b%3=2)
    (hsep : 3*((q:ℤ)*(q:ℤ)-1)<b*((q:ℤ)-(q:ℤ)%3)) :
    Function.Injective (fun p : (Fin q × Fin 3) × (Fin q × Fin 3) =>
      digit q b p.1+(q:ℤ)*digit q b p.2) := by
  intro p p' he
  have h := twoLayer_unique (q:ℤ) b
    p.1.1.val p.2.1.val p'.1.1.val p'.2.1.val
    p.1.2.val p.2.2.val p'.1.2.val p'.2.2.val
    (by exact_mod_cast hq) hb hcop hsep
    ⟨by positivity,by exact_mod_cast p.1.1.isLt⟩
    ⟨by positivity,by exact_mod_cast p.2.1.isLt⟩
    ⟨by positivity,by exact_mod_cast p'.1.1.isLt⟩
    ⟨by positivity,by exact_mod_cast p'.2.1.isLt⟩
    ⟨by positivity,by exact_mod_cast p.1.2.isLt⟩
    ⟨by positivity,by exact_mod_cast p.2.2.isLt⟩
    ⟨by positivity,by exact_mod_cast p'.1.2.isLt⟩
    ⟨by positivity,by exact_mod_cast p'.2.2.isLt⟩
    (by dsimp [digit] at he; linear_combination he)
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast h.1
    · exact_mod_cast h.2.2.1
  · apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast h.2.1
    · exact_mod_cast h.2.2.2

theorem threeColumn_exists (q : ℕ) (b : ℤ) (hq : 3≤q) (hb : 0<b)
    (hcop : b%3=1 ∨ b%3=2)
    (hsep : 3*((q:ℤ)*(q:ℤ)-1)<b*((q:ℤ)-(q:ℤ)%3)) :
    ∃ A : Finset ℤ, A.card=3*q ∧
      (∀ a ∈ A, 0≤a ∧ a≤3*((q:ℤ)-1)+2*b) ∧
      (∀ a ∈ A, ∀ c ∈ A, ∀ a' ∈ A, ∀ c' ∈ A,
        a+(q:ℤ)*c=a'+(q:ℤ)*c' → a=a' ∧ c=c') := by
  have hinj := digitWord_inj q b hq hb hcop hsep
  have hd : Function.Injective (digit q b) := by
    intro p p' hh
    have h := @hinj (p,p) (p',p) (show digit q b p+(q:ℤ)*digit q b p =
      digit q b p'+(q:ℤ)*digit q b p by rw [hh])
    exact congrArg Prod.fst h
  refine ⟨univ.image (digit q b), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hd,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  · intro a ha
    rcases mem_image.mp ha with ⟨p,_,rfl⟩
    have h1 : (p.1.val : ℤ)≤(q:ℤ)-1 := by
      have h := p.1.isLt
      omega
    have h2 : (p.2.val : ℤ)≤2 := by exact_mod_cast (show p.2.val≤2 by omega)
    dsimp [digit]
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]
  · intro a ha c hc a' ha' c' hc' he
    rcases mem_image.mp ha with ⟨p,_,rfl⟩
    rcases mem_image.mp hc with ⟨r,_,rfl⟩
    rcases mem_image.mp ha' with ⟨p',_,rfl⟩
    rcases mem_image.mp hc' with ⟨r',_,rfl⟩
    have hh := @hinj (p,r) (p',r') (show digit q b p+(q:ℤ)*digit q b r =
      digit q b p'+(q:ℤ)*digit q b r' from he)
    exact ⟨congrArg (fun t => digit q b t.1) hh,congrArg (fun t => digit q b t.2) hh⟩
end ThreeCol
#print axioms ThreeCol.digitWord_inj
#print axioms ThreeCol.threeColumn_exists
