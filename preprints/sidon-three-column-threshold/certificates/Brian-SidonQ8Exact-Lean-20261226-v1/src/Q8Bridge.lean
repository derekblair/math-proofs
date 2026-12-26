import CliqueQ8
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Max
namespace SidonClique

def PhiFreeNat (q : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+q*b = c+q*d → a=c ∧ b=d

def HasD (A : Finset ℕ) (d : ℕ) : Prop := ∃ a ∈ A, ∃ b ∈ A, b=a+d

theorem no_both (q d : ℕ) (A : Finset ℕ) (h : PhiFreeNat q A) (hd : 0<d) :
    ¬ (HasD A d ∧ HasD A (q*d)) := by
  rintro ⟨⟨a,ha,b,hb,he⟩,c,hc,e,hE,hce⟩
  have hval : e+q*a=c+q*b := by rw [he,hce,Nat.mul_add]; omega
  have hd' := (h e hE a ha c hc b hb hval).2
  omega

def bitCode (f : ℕ→Bool) : ℕ→ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (bitCode (fun i=>f (i+1)) n)

theorem bitCode_lt (f : ℕ→Bool) (n : ℕ) : bitCode f n < 2^n := by
  induction n generalizing f with
  | zero => simp [bitCode]
  | succ n ih =>
    rw [bitCode,Nat.bit_lt_two_pow_succ_iff]
    exact ih _

theorem bitCode_get (f : ℕ→Bool) (n i : ℕ) (hi : i<n) :
    (bitCode f n).testBit i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [bitCode,Nat.testBit_bit_zero]
    | succ i =>
      rw [bitCode,Nat.testBit_bit_succ,ih _ _ (by omega)]

theorem dist_mem (A : Finset ℕ) (x y : ℕ) (hx : x∈A) (hy : y∈A) :
    HasD A (max x y - min x y) := by
  rcases le_total x y with h|h
  · exact ⟨x,hx,y,hy,by rw [max_eq_right h,min_eq_left h];omega⟩
  · exact ⟨y,hy,x,hx,by rw [max_eq_left h,min_eq_right h];omega⟩

theorem selector_clique (A : Finset ℕ) (h : PhiFreeNat 8 A) :
    ∃ s : ℕ, s<512 ∧ Clique (q8Adj s) A := by
  classical
  let f : ℕ→Bool := fun i => decide (HasD A (i+1))
  let s := bitCode f 9
  refine ⟨s,by have hh:=bitCode_lt f 9;exact hh,?_⟩
  intro x hx y hy hne
  unfold q8Adj
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.2
  intro ht
  unfold q8Forbidden at ht
  rw [List.any_eq_true] at ht
  obtain ⟨i,hi,he⟩ := ht
  have hi' : i<9 := List.mem_range.mp hi
  have hb : s.testBit i= f i := bitCode_get f 9 i hi'
  rw [hb] at he
  have he' := beq_iff_eq.mp he
  have hd := dist_mem A x y hx hy
  rw [he'] at hd
  by_cases hD : HasD A (i+1)
  · simp [f,hD] at hd
    exact no_both 8 (i+1) A h (by omega) ⟨hD,hd⟩
  · simp [f,hD] at hd

theorem no24_zero (hchecks : ∀ s : ℕ, s<512 →
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true)
    (A : Finset ℕ) (hA : ∀ a∈A,a≤78) (h0 : 0∈A) (hf : PhiFreeNat 8 A) :
    A.card<24 := by
  obtain ⟨s,hs,hc⟩ := selector_clique A hf
  obtain ⟨c,hcheck⟩ := hchecks s hs
  have hcl : Clique (q8Adj s) (A.erase 0) :=
    fun x hx y hy h => hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) h
  have hsub : ∀ x∈A.erase 0, x∈q8Candidates s := by
    intro x hx
    obtain ⟨hx0,hxA⟩ := Finset.mem_erase.mp hx
    unfold q8Candidates
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have hh := hA x hxA;omega),
      by simp [hx0,hc 0 h0 x hxA (Ne.symm hx0)]⟩
  have hh := check_sound (q8Adj s) c _ _ hcheck (A.erase 0) hcl hsub
  rw [Finset.card_erase_of_mem h0] at hh
  omega

theorem no24_general (hchecks : ∀ s : ℕ, s<512 →
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true)
    (A : Finset ℕ) (hA : ∀ a∈A,a≤78) (hf : PhiFreeNat 8 A) :
    A.card<24 := by
  classical
  by_cases he : A.Nonempty
  · let a := A.min' he
    have ha : a∈A := Finset.min'_mem A he
    have hmin : ∀ x∈A, a≤x := fun x hx=>Finset.min'_le A x hx
    let B := A.image (fun x=>x-a)
    have hcard : B.card=A.card := Finset.card_image_of_injOn (by
      intro x hx y hy hh
      have hx' := hmin x hx;have hy' := hmin y hy
      change x-a=y-a at hh
      omega)
    have hB : ∀ x∈B,x≤78 := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      have hh := hA v hv
      omega
    have hB0 : 0∈B := Finset.mem_image.mpr ⟨a,ha,by omega⟩
    have hfree : PhiFreeNat 8 B := by
      intro x hx y hy z hz w hw hv
      obtain ⟨x',hx',rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨y',hy',rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨z',hz',rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨w',hw',rfl⟩:=Finset.mem_image.mp hw
      have hx1:=hmin x' hx';have hy1:=hmin y' hy'
      have hz1:=hmin z' hz';have hw1:=hmin w' hw'
      have heq : x'+8*y'=z'+8*w' := by omega
      obtain ⟨he1,he2⟩:=hf x' hx' y' hy' z' hz' w' hw' heq
      simp [he1,he2]
    exact hcard ▸ no24_zero hchecks B hB hB0 hfree
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

end SidonClique
#print axioms SidonClique.no_both
#print axioms SidonClique.bitCode_lt
#print axioms SidonClique.bitCode_get
#print axioms SidonClique.selector_clique
#print axioms SidonClique.no24_zero
#print axioms SidonClique.no24_general

