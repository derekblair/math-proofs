import Q8Bridge
import Mathlib.Data.Fintype.Fin
namespace SidonClique

def q8Tap (i : Fin 24) : ℕ := 11*(i.val/3)+i.val%3

theorem q8Tap_inj : Function.Injective q8Tap := by
  intro i j h
  apply Fin.ext
  unfold q8Tap at h
  have hi : i.val<24 := i.isLt
  have hj : j.val<24 := j.isLt
  omega

def q8Witness : Finset ℕ := Finset.univ.image q8Tap

theorem q8Witness_card : q8Witness.card=24 := by
  unfold q8Witness
  rw [Finset.card_image_of_injective _ q8Tap_inj]
  simp

theorem q8Witness_bound : ∀ a∈q8Witness,a≤79 := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  have hv := i.isLt
  unfold q8Tap
  omega

theorem residue9 : ∀ a b c d : Fin 3,
    (a.val+8*b.val)%11=(c.val+8*d.val)%11 → a.val=c.val ∧ b.val=d.val := by decide

theorem q8Witness_free : PhiFreeNat 8 q8Witness := by
  intro a ha b hb c hc d hd hab
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hc
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hd
  have hi':=i.isLt
  have hj':=j.isLt
  have hk':=k.isLt
  have hl':=l.isLt
  unfold q8Tap at hab ⊢
  have he : (i.val%3+8*(j.val%3))+11*(i.val/3+8*(j.val/3)) =
      (k.val%3+8*(l.val%3))+11*(k.val/3+8*(l.val/3)) := by omega
  have hmod := congrArg (fun x : ℕ => x%11) he
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hmod
  have hds : i.val%3=k.val%3 ∧ j.val%3=l.val%3 :=
    residue9 ⟨i.val%3,by omega⟩ ⟨j.val%3,by omega⟩
      ⟨k.val%3,by omega⟩ ⟨l.val%3,by omega⟩ hmod
  obtain ⟨h1,h2⟩:=hds
  have hh : i.val/3+8*(j.val/3)=k.val/3+8*(l.val/3) := by omega
  have hhi : i.val/3<8 := by omega
  have hhj : j.val/3<8 := by omega
  have hhk : k.val/3<8 := by omega
  have hhl : l.val/3<8 := by omega
  have hq : i.val/3=k.val/3 ∧ j.val/3=l.val/3 := by omega
  simp [h1,h2,hq.1,hq.2]

end SidonClique
#print axioms SidonClique.q8Witness_card
#print axioms SidonClique.q8Witness_bound
#print axioms SidonClique.q8Witness_free

