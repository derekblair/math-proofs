import Lower
open Finset
namespace ThreeColLower

def smallResidue (q : ℕ) (p : Fin 3 × Fin 3) : ℕ :=
  (p.1.val+q*p.2.val)%9

theorem finite_nine_good : ∀ r : Fin 9, r.val=3 ∨ r.val=6 →
  ∀ p t : Fin 3 × Fin 3, smallResidue r.val p=smallResidue r.val t → p=t := by decide

theorem residue_inj (q : ℕ) (hr : q%9=3 ∨ q%9=6) :
  Function.Injective (smallResidue q) := by
  let r : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  intro p t h
  apply finite_nine_good r hr
  unfold smallResidue at *
  have hm (p : Fin 3 × Fin 3) :
      (p.1.val+q*p.2.val)%9=(p.1.val+(q%9)*p.2.val)%9 := by
    rw [Nat.add_mod,Nat.mul_mod q p.2.val]
    simp [Nat.add_mod,Nat.mul_mod]
  rwa [hm p,hm t] at h

theorem radix (q a b c d : ℕ) (hq : 0<q) (ha : a<q) (hc : c<q)
    (he : a+q*b=c+q*d) : a=c ∧ b=d := by
  have hm := congrArg (fun x => x%q) he
  have h1 : (a+q*b)%q=a := by simp [Nat.add_mod,Nat.mod_eq_of_lt ha]
  have h2 : (c+q*d)%q=c := by simp [Nat.add_mod,Nat.mod_eq_of_lt hc]
  change (a+q*b)%q=(c+q*d)%q at hm
  rw [h1,h2] at hm
  subst c
  exact ⟨rfl,by exact Nat.eq_of_mul_eq_mul_left hq (by omega)⟩

def digit9 (q : ℕ) (p : Fin 3 × Fin q) : ℕ :=
  p.1.val+9*p.2.val

theorem word_inj (q : ℕ) (hq : 0<q) (hr : q%9=3 ∨ q%9=6) :
  Function.Injective (fun p : (Fin 3 × Fin q) × (Fin 3 × Fin q) =>
    digit9 q p.1+q*digit9 q p.2) := by
  intro p t he
  have h : p.1.1.val+q*p.2.1.val+9*(p.1.2.val+q*p.2.2.val)=
    t.1.1.val+q*t.2.1.val+9*(t.1.2.val+q*t.2.2.val) := by
    dsimp [digit9] at he
    nlinarith [he]
  have hm := congrArg (fun x => x%9) h
  have hm' : smallResidue q (p.1.1,p.2.1)=smallResidue q (t.1.1,t.2.1) := by
    change (p.1.1.val+q*p.2.1.val+9*(p.1.2.val+q*p.2.2.val))%9 =
       (t.1.1.val+q*t.2.1.val+9*(t.1.2.val+q*t.2.2.val))%9 at hm
    simpa [smallResidue,Nat.add_mod,Nat.mul_mod] using hm
  have hp := @residue_inj q hr (p.1.1,p.2.1) (t.1.1,t.2.1) hm'
  have hp1 := congrArg (fun z : Fin 3 × Fin 3 => z.1) hp
  have hp2 := congrArg (fun z : Fin 3 × Fin 3 => z.2) hp
  change p.1.1=t.1.1 at hp1
  change p.2.1=t.2.1 at hp2
  rw [hp1,hp2] at h
  have hh : p.1.2.val+q*p.2.2.val=t.1.2.val+q*t.2.2.val := by omega
  have hrx := radix q _ _ _ _ hq p.1.2.isLt t.1.2.isLt hh
  exact Prod.ext (Prod.ext hp1 (Fin.ext hrx.1)) (Prod.ext hp2 (Fin.ext hrx.2))

theorem upper9 (q : ℕ) (hq : 0<q) (hr : q%9=3 ∨ q%9=6) :
  ∃ A : Finset ℕ, A.card=3*q ∧ (∀ a∈A, a≤9*q-7) ∧ PhiFree q A := by
  have hi := word_inj q hq hr
  have hd : Function.Injective (digit9 q) := by
    intro p t h
    have h' := @hi (p,p) (t,p) (show digit9 q p+q*digit9 q p=digit9 q t+q*digit9 q p by rw [h])
    exact congrArg Prod.fst h'
  refine ⟨univ.image (digit9 q),?_,?_,?_⟩
  · rw [card_image_of_injective _ hd,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · intro a ha
    rcases mem_image.mp ha with ⟨p,_,rfl⟩
    dsimp [digit9]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  · intro a ha b hb c hc d hd he
    rcases mem_image.mp ha with ⟨p,_,rfl⟩
    rcases mem_image.mp hb with ⟨r,_,rfl⟩
    rcases mem_image.mp hc with ⟨t,_,rfl⟩
    rcases mem_image.mp hd with ⟨s,_,rfl⟩
    have h := @hi (p,r) (t,s) he
    exact ⟨congrArg (fun z => digit9 q z.1) h,congrArg (fun z => digit9 q z.2) h⟩

theorem exact_infinite (q : ℕ) (hq : 7≤q) (hr : q%9=3 ∨ q%9=6) :
  (∃ A : Finset ℕ, A.card=3*q ∧ (∀ a∈A,a≤9*q-7) ∧ PhiFree q A) ∧
  (∀ A : Finset ℕ, A.card=3*q → (∀ a∈A,a≤9*q-8) → ¬ PhiFree q A) :=
  ⟨upper9 q (by omega) hr,fun A hc hb hf => no_small_span q hq A hc hb hf⟩

end ThreeColLower
#print axioms ThreeColLower.finite_nine_good
#print axioms ThreeColLower.residue_inj
#print axioms ThreeColLower.radix
#print axioms ThreeColLower.word_inj
#print axioms ThreeColLower.upper9
#print axioms ThreeColLower.exact_infinite
