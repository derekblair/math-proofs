import URMSerialIndex
import URMPulseMask

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

/-- Equal-length inputs. Clear costs a complement and AND,
set costs one OR. -/
def zipRev (f : Bool → Bool → Bool) (w : ℕ) :
    List Bool → List Bool → List Bool → ℕ → ℕ → HeadTape.Mixed
  | a::xs, b::ys, s, g, p => zipRev f w xs ys (f a b::s) (g+w) (p+7)
  | _, _, s, g, p => ⟨s,g,p+1⟩

theorem zipRev_eq (f : Bool → Bool → Bool) (w : ℕ) (x y : Bus m)
    (s : List Bool) (g p : ℕ) :
    zipRev f w (List.ofFn x) (List.ofFn y) s g p =
      ⟨(List.ofFn (fun i => f (x i) (y i))).reverse ++ s,g+w*m,p+7*m+1⟩ := by
  induction m generalizing s g p with
  | zero => simp [zipRev]
  | succ m ih =>
    simp only [List.ofFn_succ,zipRev,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.mul_succ]
    congr 1 <;> omega

def zipPass (f : Bool → Bool → Bool) (w : ℕ) (x y : List Bool) : HeadTape.Mixed :=
  let u := zipRev f w x y [] 0 0
  let z := HeadTape.restore u.bits [] u.extra
  ⟨z.1,u.gates,z.2⟩

theorem zipPass_eq (f : Bool → Bool → Bool) (w : ℕ) (x y : Bus m) :
    zipPass f w (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (fun i => f (x i) (y i)),w*m,passFee m⟩ := by
  simp only [zipPass,zipRev_eq,HeadTape.restore_eq,List.reverse_reverse,List.append_nil,
    List.length_reverse,List.length_ofFn,zero_add,passFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.zipRev_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.zipPass_eq
