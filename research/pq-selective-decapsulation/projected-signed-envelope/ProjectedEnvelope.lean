
namespace ProjectedEnvelope
universe u

def diffs {A : Type u} [DecidableEq A] : List (A × A) → Nat
 | [] => 0
 | (x,y)::xs => if x=y then diffs xs else 1+diffs xs

def middle {A : Type u} [DecidableEq A] : Nat → List (A×A) → List A
 | _, [] => []
 | budget,(x,y)::xs =>
   if x=y then x::middle budget xs else
   match budget with
   | 0 => x::middle 0 xs
   | e+1 => y::middle e xs

def leftDist {A : Type u} [DecidableEq A] : List (A×A) → List A → Nat
 | (x,_)::xs, y::ys => if x=y then leftDist xs ys else 1+leftDist xs ys
 | _, _ => 0

def rightDist {A : Type u} [DecidableEq A] : List (A×A) → List A → Nat
 | (_,x)::xs, y::ys => if x=y then rightDist xs ys else 1+rightDist xs ys
 | _, _ => 0

theorem middle_length {A : Type u} [DecidableEq A] (ps : List (A×A)) (e : Nat) :
    (middle e ps).length=ps.length := by
  induction ps generalizing e with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a=b
    · simp [middle,h,ih]
    · cases e <;> simp [middle,h,ih]

theorem middle_counts {A : Type u} [DecidableEq A] (ps : List (A×A)) (e : Nat) :
    leftDist ps (middle e ps) = min e (diffs ps) ∧
    rightDist ps (middle e ps) = diffs ps - min e (diffs ps) := by
  induction ps generalizing e with
  | nil => simp [leftDist,rightDist,diffs]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a=b
    · subst b
      simpa [middle,leftDist,rightDist,diffs] using ih e
    · cases e with
      | zero =>
        have hn : b≠a := fun e => h e.symm
        simp [middle,leftDist,rightDist,diffs,h,hn, (ih 0).1,(ih 0).2]
      | succ e =>
        have ⟨hl,hr⟩ := ih e
        simp [middle,leftDist,rightDist,diffs,h,hl,hr] <;> omega

theorem common_word_radius {A : Type u} [DecidableEq A]
    (ps : List (A×A)) (e : Nat) (h : diffs ps ≤ e+e) :
    ∃ w : List A, w.length=ps.length ∧ leftDist ps w≤e ∧ rightDist ps w≤e := by
  have ⟨h1,h2⟩ := middle_counts ps e
  exact ⟨middle e ps,middle_length ps e,by omega,by omega⟩

theorem projected_alphabet_min (lambda : Nat) (h : 256 ≤ 28*lambda) :
    10 ≤ lambda := by omega

theorem helper_fixed_byte_floor (bytes : Nat) (h : 32*256 ≤ 28*(8*bytes)) :
    37 ≤ bytes := by omega

theorem words_and_total_bytes :
    56-2*12=32 ∧ (32-4)*10=280 ∧ (64-32)*10=320 ∧
    64*1088+16+40+3309=72997 ∧ 64*1088+16+1024+3309=73981 := by decide

theorem separate_binary_lane_impossible : ¬(2*(64-56+2*12+1) ≤ 64-4+1) := by decide

#print axioms common_word_radius
#print axioms projected_alphabet_min
#print axioms helper_fixed_byte_floor
#print axioms words_and_total_bytes
end ProjectedEnvelope
