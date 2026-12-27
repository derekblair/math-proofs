import Mathlib
open Finset
namespace LawMissingArc2

def D1 : Finset ℕ := {0,3}
def D2 : Finset ℕ := {0,1,2,6}
def addset (A B : Finset ℕ) : Finset ℕ := (A ×ˢ B).image (fun p => p.1+p.2)
def modsum (A B : Finset ℕ) : Finset ℕ := (A ×ˢ B).image (fun p => (p.1+p.2)%10)
def aff (u t x : ℕ) : ℕ := (u*(x+t))%10
def preimage (u t : Fin 10) (D : Finset ℕ) : Finset ℕ :=
  (range 8).filter (fun x => aff u.val t.val x ∈ D)

-- Exact source hypothesis N=8,z=2,M=10,u=1,t~=9, plus directness.
theorem source_hypothesis : modsum D1 D2 =
    range 10 \ ((range 2).image (fun j => (1*(j+9-2))%10)) ∧
    (modsum D1 D2).card=D1.card*D2.card := by decide

-- Finite injection without depending on versions of modular cancellation lemmas.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem affine_injective_finite : ∀ (u t : Fin 10), Nat.Coprime u.val 10 →
    ∀ (x y : Fin 8), aff u.val t.val x.val = aff u.val t.val y.val → x = y := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_no_lift : ∀ (u t1 t2 : Fin 10), Nat.Coprime u.val 10 →
    (preimage u t1 D1).image (aff u.val t1.val)=D1 →
    (preimage u t2 D2).image (aff u.val t2.val)=D2 →
    addset (preimage u t1 D1) (preimage u t2 D2) ≠ range 8 := by
  decide

theorem preimage_of_image (u t : Fin 10) (D A : Finset ℕ)
    (hu : Nat.Coprime u.val 10) (hA : A ⊆ range 8)
    (hD : A.image (aff u.val t.val)=D) : preimage u t D = A := by
  ext x
  rw [preimage,mem_filter]
  constructor
  · rintro ⟨hx,hxd⟩
    rw [←hD] at hxd
    obtain ⟨y,hy,he⟩ := mem_image.mp hxd
    have hx' : x < 8 := mem_range.mp hx
    have hy' : y < 8 := mem_range.mp (hA hy)
    have he' : (⟨y,hy'⟩ : Fin 8) = ⟨x,hx'⟩ :=
      affine_injective_finite u t hu ⟨y,hy'⟩ ⟨x,hx'⟩ he
    have hyx : y=x := congrArg Fin.val he'
    simpa only [hyx] using hy
  · intro hx
    exact ⟨hA hx,hD ▸ mem_image_of_mem (aff u.val t.val) hx⟩

-- Stronger than the thesis conclusion: no common unit and independently chosen translations.
theorem no_sum_system_lift (u t1 t2 : Fin 10) (hu : Nat.Coprime u.val 10)
    (A B : Finset ℕ) (hA : A.image (aff u.val t1.val)=D1)
    (hB : B.image (aff u.val t2.val)=D2) : addset A B ≠ range 8 := by
  intro h
  have hAn : A.Nonempty := by
    have hd : 0∈D1 := by decide
    rw [←hA] at hd
    obtain ⟨x,hx,_⟩:=mem_image.mp hd
    exact ⟨x,hx⟩
  have hBn : B.Nonempty := by
    have hd : 0∈D2 := by decide
    rw [←hB] at hd
    obtain ⟨x,hx,_⟩:=mem_image.mp hd
    exact ⟨x,hx⟩
  obtain ⟨a,ha⟩:=hAn
  obtain ⟨b,hb⟩:=hBn
  have hAs : A⊆range 8 := by
    intro x hx
    have hm : x+b∈addset A B := mem_image.mpr ⟨(x,b),mem_product.mpr ⟨hx,hb⟩,rfl⟩
    rw [h,mem_range] at hm
    exact mem_range.mpr (by omega)
  have hBs : B⊆range 8 := by
    intro x hx
    have hm : a+x∈addset A B := mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,rfl⟩
    rw [h,mem_range] at hm
    exact mem_range.mpr (by omega)
  have h1 := preimage_of_image u t1 D1 A hu hAs hA
  have h2 := preimage_of_image u t2 D2 B hu hBs hB
  exact finite_no_lift u t1 t2 hu (by rw [h1,hA]) (by rw [h2,hB]) (by rw [h1,h2,h])

end LawMissingArc2
#print axioms LawMissingArc2.source_hypothesis
#print axioms LawMissingArc2.affine_injective_finite
#print axioms LawMissingArc2.finite_no_lift
#print axioms LawMissingArc2.no_sum_system_lift

