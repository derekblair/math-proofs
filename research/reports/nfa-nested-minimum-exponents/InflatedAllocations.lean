import PositiveBlockWords

namespace InflatedAllocations
open PositiveBlockWords
open scoped BigOperators

variable {A : Type*}

def padLengths (bs : List (ℕ×A)) : List ℕ :=
  bs.map fun b => b.1+1

def padding (bs : List (ℕ×A)) : ℕ := (padLengths bs).sum

def squareCost (bs : List (ℕ×A)) : ℕ :=
  ((padLengths bs).map fun n => n^2).sum

theorem inflate_length (bs : List (ℕ×A)) :
    (inflate bs).length = bs.length+padding bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,a⟩ := b
    simp only [inflate,List.cons_append,List.length_cons,List.length_append,List.length_replicate,
      padding,padLengths,List.map_cons,List.sum_cons]
    unfold padding padLengths at ih
    omega

/-- Encode k+1 positive pads by storing k. The letters come in exactly
their original skeleton order. -/
def pack (w : List A) (s : Fin w.length → ℕ) : List (ℕ×A) :=
  List.ofFn fun i => (s i-1,w.get i)

@[simp] theorem pack_length (w : List A) (s : Fin w.length → ℕ) :
    (pack w s).length=w.length := by simp [pack]

@[simp] theorem pack_skeleton (w : List A) (s : Fin w.length → ℕ) :
    (pack w s).map Prod.snd=w := by
  unfold pack
  rw [List.map_ofFn]
  exact List.ofFn_get w

theorem pack_pads (w : List A) (s : Fin w.length → ℕ)
    (hs : ∀ i, 1 ≤ s i) : padLengths (pack w s)=List.ofFn s := by
  unfold padLengths pack
  rw [List.map_ofFn]
  congr 1
  funext i
  have := hs i
  change s i - 1 + 1 = s i
  omega

theorem pack_padding (w : List A) (s : Fin w.length → ℕ)
    (hs : ∀ i, 1 ≤ s i) : padding (pack w s)=∑ i,s i := by
  rw [padding,pack_pads w s hs,List.sum_ofFn]

theorem pack_squareCost (w : List A) (s : Fin w.length → ℕ)
    (hs : ∀ i, 1 ≤ s i) : squareCost (pack w s)=∑ i,(s i)^2 := by
  rw [squareCost,pack_pads w s hs,List.map_ofFn,List.sum_ofFn]
  rfl

theorem pack_inflate (w : List A) (s : Fin w.length→ℕ)
    (hs : ∀ i, 1 ≤ s i) :
    (inflate (pack w s)).filterMap id=w ∧
      (inflate (pack w s)).length = w.length+∑ i,s i ∧
      squareCost (pack w s)=∑ i,(s i)^2 := by
  exact ⟨(decoded_inflate (pack w s)).trans (pack_skeleton w s),
    by rw [inflate_length,pack_length,pack_padding w s hs],pack_squareCost w s hs⟩

/-- Same construction for an independently named skeleton-length m. -/
theorem allocation_word (w : List A) {m n : ℕ} (hw : w.length=m)
    (s : Fin m→ℕ) (hs : ∀ i, 1 ≤ s i) (hlen : m+(∑ i,s i)=n) :
    ∃ bs : List (ℕ×A), bs.length=m ∧
      (inflate bs).filterMap id=w ∧ (inflate bs).length=n ∧
      squareCost bs=∑ i,(s i)^2 := by
  subst m
  obtain ⟨h₁,h₂,h₃⟩ := pack_inflate w s hs
  exact ⟨pack w s,pack_length w s,h₁,h₂.trans hlen,h₃⟩

/-- Recover the actual positive pad vector and its exact length/cost sums
from any profile admitted by the positive gate. -/
theorem unpack (bs : List (ℕ×A)) :
    ∃ s : Fin bs.length → ℕ, (∀ i, 1 ≤ s i) ∧
      (inflate bs).length=bs.length+∑ i,s i ∧
      squareCost bs=∑ i,(s i)^2 := by
  let s : Fin bs.length → ℕ := fun i => (bs.get i).1+1
  have hp : padLengths bs=List.ofFn s := by
    unfold padLengths s
    conv_lhs => rw [← List.ofFn_get bs,List.map_ofFn]
    rfl
  refine ⟨s,fun _ => Nat.succ_pos _,?_,?_⟩
  · rw [inflate_length,padding,hp,List.sum_ofFn]
  · rw [squareCost,hp,List.map_ofFn,List.sum_ofFn]
    rfl

theorem allocation_word_real (w : List A) {m n : ℕ} (hw : w.length=m)
    (s : Fin m→ℕ) (hs : ∀ i, 1 ≤ s i) (hlen : m+(∑ i,s i)=n) :
    ∃ bs : List (ℕ×A), bs.length=m ∧
      (inflate bs).filterMap id=w ∧ (inflate bs).length=n ∧
      (squareCost bs : ℝ)=∑ i,(s i:ℝ)^2 := by
  obtain ⟨bs,h₁,h₂,h₃,h₄⟩ := allocation_word w hw s hs hlen
  exact ⟨bs,h₁,h₂,h₃,by exact_mod_cast h₄⟩

theorem squareCost_eq_map (bs : List (ℕ×A)) :
    squareCost bs = (bs.map (fun b => (b.1+1)^2)).sum := by
  rw [squareCost,padLengths,List.map_map]
  rfl

theorem unpack_real (bs : List (ℕ×A)) :
    ∃ s : Fin (bs.map Prod.snd).length → ℕ, (∀ i, 1 ≤ s i) ∧
      (inflate bs).length=(bs.map Prod.snd).length+∑ i,s i ∧
      (((bs.map (fun b => (b.1+1)^2)).sum : ℕ) : ℝ)=∑ i,(s i:ℝ)^2 := by
  have convert_length (m : ℕ) (e : bs.length=m) :
      ∃ s : Fin m → ℕ, (∀ i, 1 ≤ s i) ∧
        (inflate bs).length=m+∑ i,s i ∧
        (((bs.map (fun b => (b.1+1)^2)).sum : ℕ) : ℝ)=∑ i,(s i:ℝ)^2 := by
    subst m
    obtain ⟨s,hp,hl,hq⟩ := unpack bs
    exact ⟨s,hp,hl,by rw [← squareCost_eq_map]; exact_mod_cast hq⟩
  exact convert_length _ (by simp)

#print axioms unpack_real
#print axioms inflate_length
#print axioms allocation_word
#print axioms allocation_word_real
#print axioms unpack
end InflatedAllocations
