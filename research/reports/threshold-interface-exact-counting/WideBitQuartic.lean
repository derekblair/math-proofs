import Lean
namespace WideBits

def inputBit (s a b : Bool) : Nat := s.toNat * a.toNat + (1-s.toNat)*b.toNat

theorem signed_column_selector (s a b : Bool) :
    inputBit s a b = (if s then a else b).toNat := by
  cases s <;> cases a <;> cases b <;> decide

def sampledProduct : List Int → Int
  | [] => 1
  | x::xs => (1-x)*sampledProduct xs

theorem all_pass (xs : List Int) (hz : ∀ x ∈ xs, x=0) : sampledProduct xs=1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := hz y (by simp)
    have ht : ∀ x ∈ ys, x=0 := by
      intro v hv
      exact hz v (List.mem_cons_of_mem y hv)
    simp [sampledProduct,hy,ih ht]

theorem singleton_detects (xs : List Int) (h : 1 ∈ xs) : sampledProduct xs=0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with (rfl|h)
    · simp [sampledProduct]
    · simp [sampledProduct,ih h]

theorem no_template_rectangle (x x' y y' a a' b b' : Int)
    (hx : x ≠ x') (hy : y ≠ y')
    (h1 : x*y=a+b) (h2 : x*y'=a+b') (h3 : x'*y=a'+b) (h4 : x'*y'=a'+b') :
    False := by
  have h : (x-x')*(y-y')=0 := by grind
  have ha : x-x'≠0 := by omega
  have hb : y-y'≠0 := by omega
  exact (Int.mul_ne_zero ha hb) h

def sideOne : List (Int × Int) → Int
  | [] => 1
  | (a,_) :: t => a * sideOne t

def sideTwo : List (Int × Int) → Int
  | [] => 1
  | (_,b) :: t => b * sideTwo t

def mono : List (Int × Int) → Int
  | [] => 1
  | (a,b) :: t => (a*b)*mono t

theorem separate (t : List (Int × Int)) : mono t = sideOne t * sideTwo t := by
  induction t with
  | nil => rfl
  | cons x y ih =>
    rcases x with ⟨a,b⟩
    simp [mono,sideOne,sideTwo,ih]
    grind

#print axioms signed_column_selector
#print axioms all_pass
#print axioms singleton_detects
#print axioms no_template_rectangle
#print axioms separate
end WideBits
