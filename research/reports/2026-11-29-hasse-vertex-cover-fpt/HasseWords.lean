import HasseFiniteTarget

/-! Little-endian words may have high zero padding. Addition
produces one extra carry bit so the result is exact at every width. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT

def bit (b : Bool) : ℕ := if b then 1 else 0

def value : List Bool → ℕ
  | [] => 0
  | b :: l => bit b + 2 * value l

theorem pad_word (l : List Bool) :
    ∃ p, l = encodeCount (value l) ++ List.replicate p false := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons b l ih =>
    obtain ⟨p,h⟩ := ih
    by_cases z : bit b = 0 ∧ value l = 0
    · obtain ⟨hb,hv⟩ := z
      have g : b = false := by cases b <;> simp_all [bit]
      have t : l = List.replicate p false := by simpa [hv,encodeCount] using h
      refine ⟨p+1,?_⟩
      rw [value,hb,hv]
      simp [encodeCount,List.replicate_succ,g,t]
    · have k : bit b < 2 := by cases b <;> decide
      have nz : bit b ≠ 0 ∨ value l ≠ 0 := by omega
      refine ⟨p,?_⟩
      rw [value,encodeCount,Nat.digits_add 2 (by decide) _ _ k nz,List.map_cons,List.cons_append]
      have e : (bit b == 1) = b := by cases b <;> rfl
      rw [e]
      exact congrArg (List.cons b) h

def sumBit (a b c : Bool) := (a ^^ b) ^^ c
def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem full_adder (a b c : Bool) :
    bit (sumBit a b c) + 2*bit (carry a b c) = bit a + bit b + bit c := by
  cases a <;> cases b <;> cases c <;> decide

def addWord : List Bool → List Bool → Bool → List Bool
  | a :: x, b :: y, c => sumBit a b c :: addWord x y (carry a b c)
  | _, _, c => [c]

theorem addWord_spec (x y : List Bool) (c : Bool) (h : x.length = y.length) :
    (addWord x y c).length = x.length+1 ∧
    value (addWord x y c) = value x + value y + bit c := by
  induction x generalizing y c with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    simp [addWord,value]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨e,f⟩ := ih y (carry a b c) (by simpa using h)
      have := full_adder a b c
      simp only [addWord,value,List.length_cons,e,f]
      constructor
      · trivial
      · omega

end HasseCounting.Stack
