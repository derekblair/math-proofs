import Lean

namespace CoarseScoreMoments

def roots : List Int → Int → Int
  | [], _ => 1
  | r::rs, x => (x-r) * roots rs x

theorem roots_zero_of_mem : (rs : List Int) → (x : Int) → x ∈ rs → roots rs x = 0
  | [], _, h => by simp at h
  | r::rs, x, h => by
    simp only [List.mem_cons] at h
    rcases h with he | hl
    · simp [roots,he]
    · simp [roots,roots_zero_of_mem rs x hl]

theorem roots_ne_zero_of_not_mem : (rs : List Int) → (x : Int) → x ∉ rs → roots rs x ≠ 0
  | [], x, h => by simp [roots]
  | r::rs, x, h => by
    have hr : x ≠ r := by intro he; exact h (by simp [he])
    have ht : x ∉ rs := by intro he; exact h (List.mem_cons_of_mem _ he)
    have h0 : x-r ≠ 0 := by omega
    simpa [roots] using fun he : (x-r) * roots rs x = 0 =>
      (Int.mul_eq_zero.mp he).elim h0 (roots_ne_zero_of_not_mem rs x ht)

def select (rs : List Int) (j : Nat) : List (Int × Int) → Int
  | [] => 0
  | (u,v)::ps => roots rs u * v^j + select rs j ps

def fiberMoment (q : Int) (j : Nat) : List (Int × Int) → Int
  | [] => 0
  | (u,v)::ps => (if u=q then v^j else 0) + fiberMoment q j ps

theorem select_eq (q : Int) (rs : List Int) (j : Nat) :
    (ps : List (Int × Int)) →
    (∀ p ∈ ps, p.1 ∈ q::rs) →
    select rs j ps = roots rs q * fiberMoment q j ps
  | [], h => by simp [select,fiberMoment]
  | (u,v)::ps, h => by
    have hu := h (u,v) (by simp)
    have hp : ∀ p ∈ ps, p.1 ∈ q::rs := fun p hm => h p (List.mem_cons_of_mem _ hm)
    simp only [List.mem_cons] at hu
    rcases hu with he|hr
    · simp only [select,fiberMoment,select_eq q rs j ps hp]
      simp [he, Int.mul_add]
    · by_cases he : u=q
      · simp only [select,fiberMoment,select_eq q rs j ps hp]
        simp [he, Int.mul_add]
      · simp [select,fiberMoment,he,roots_zero_of_mem rs u hr,select_eq q rs j ps hp]

def signedMoment (i : Nat) : List (Int × Int) → Int
  | [] => 0
  | (x,w)::xs => w*x^i + signedMoment i xs

def tensorMoment (i j : Nat) (ys : List (Int × Int)) : List (Int × Int) → Int
  | [] => 0
  | (x,w)::xs => (w*x^i)*signedMoment j ys + tensorMoment i j ys xs

theorem tensor_factor (i j : Nat) (ys : List (Int × Int)) :
    (xs : List (Int × Int)) →
    tensorMoment i j ys xs = signedMoment i xs * signedMoment j ys
  | [] => by simp [tensorMoment,signedMoment]
  | (x,w)::xs => by simp [tensorMoment,signedMoment,tensor_factor i j ys xs,Int.add_mul]

theorem tensor_low_degree_zero (xs ys : List (Int × Int)) (a b i j : Nat)
    (hx : ∀ k < a, signedMoment k xs = 0)
    (hy : ∀ k < b, signedMoment k ys = 0)
    (h : i+j < a+b) : tensorMoment i j ys xs = 0 := by
  rw [tensor_factor]
  by_cases hi : i<a
  · simp [hx i hi]
  · simp [hy j (by omega)]

#print axioms roots_ne_zero_of_not_mem
#print axioms select_eq
#print axioms tensor_factor
#print axioms tensor_low_degree_zero
end CoarseScoreMoments
