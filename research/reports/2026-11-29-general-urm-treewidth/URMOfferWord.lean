import URMHeadMux
import URMCodePadded

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
open Sequential.HeadTape (restore restore_eq)

structure Triple where
  main : List Bool
  first : List Bool
  second : List Bool
  rest : List Bool
  work : ℕ

/-- One countdown test, a tested pop and three pushes. Even a
destination unused in this phase gets a full scratch copy. The
prefix lemma below keeps the short-input exit unreachable. -/
def fan : ℕ → List Bool → List Bool → List Bool → List Bool → ℕ → Triple
  | 0, s, x, y, z, p => ⟨x,y,z,s,p+1⟩
  | _+1, [], x, y, z, p => ⟨x,y,z,[],p+2⟩
  | d+1, a::s, x, y, z, p => fan d s (a::x) (a::y) (a::z) (p+10)

theorem fan_eq (u s x y z : List Bool) (p : ℕ) :
    fan u.length (u ++ s) x y z p =
      ⟨u.reverse ++ x,u.reverse ++ y,u.reverse ++ z,s,p+10*u.length+1⟩ := by
  induction u generalizing x y z p with
  | nil => rfl
  | cons a u ih =>
    simp only [List.length_cons,List.cons_append,fan,ih,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    congr 1 <;> omega

/-- Return each of the three words in little-endian order. -/
def word (d : ℕ) (bits : List Bool) : Triple :=
  let w := fan d bits [] [] [] 0
  let a := restore w.main [] w.work
  let b := restore w.first [] a.2
  let c := restore w.second [] b.2
  ⟨a.1,b.1,c.1,w.rest,c.2⟩

theorem word_eq {d : ℕ} (u : Bus d) (s : List Bool) :
    word d (List.ofFn u ++ s) =
      ⟨List.ofFn u,List.ofFn u,List.ofFn u,s,25*d+4⟩ := by
  have h := fan_eq (List.ofFn u) s [] [] [] 0
  rw [List.length_ofFn] at h
  simp only [word,h,restore_eq,List.append_nil,List.reverse_reverse,
    List.length_reverse,List.length_ofFn]
  congr 1 <;> omega

/-- Add a test per position and four phase exits, including
empty phases. This counts tests on supplied dimensions. -/
def fee (h d : ℕ) := h*(25*d+5)+4

theorem fee_le (h d : ℕ) : fee h d ≤ 4*paddedCost h d+4 := by
  unfold fee paddedCost
  rw [mul_left_comm 4 h]
  apply Nat.add_le_add_right
  by_cases z : h = 0
  · simp [z]
  apply Nat.mul_le_mul_left
  have a : 6*d+1+5*(d+1) ≤ h*(6*d+1+5*(d+1)) :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.fan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.word_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.fee_le
