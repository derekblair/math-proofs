import URMKeyBitsFields
import URMSequentialBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing
def rowWidth (b n m : ℕ) :=
  let w := fieldWidth b n m
  spanBits 1 b + (spanBits 1 b + (spanBits (w+w) m + (spanBits 1 m + spanBits w (b+m))))

def rowField (b n m : ℕ) : BitField (Row b n m) (rowWidth b n m) :=
  let v := vertexField b n m
  let masks := flag.vector b
  masks.pair (masks.pair (((v.pair v).vector m).pair
    ((flag.vector m).pair (rankField b n m))))

/-- Dimensions are self-delimiting unary fields. Once both have been
read, the widths of all remaining fields are known. -/
def tag : ℕ → List Bool → List Bool
  | 0, xs => false::xs
  | k+1, xs => true::tag k xs

theorem tag_length (k : ℕ) (xs : List Bool) : (tag k xs).length = k+1+xs.length := by
  induction k with
  | zero => simp [tag,add_comm]
  | succ k ih => rw [tag,List.length_cons,ih]; omega

theorem tag_inj (j k : ℕ) (xs ys : List Bool) (h : tag j xs = tag k ys) :
    j = k ∧ xs = ys := by
  induction j generalizing k with
  | zero => cases k <;> simp_all [tag]
  | succ j ih =>
    cases k with
    | zero => simp [tag] at h
    | succ k =>
      have eq : true::tag j xs = true::tag k ys := h
      have a := ih k (List.cons.inj eq).2
      exact ⟨congrArg Nat.succ a.1,a.2⟩

variable {b : ℕ}

def encodeKey (x : State b) :=
  tag x.1 (tag x.2.1 (List.ofFn ((rowField b x.1 x.2.1).bits x.2.2)))

theorem key_inj : Function.Injective (encodeKey (b := b)) := by
  rintro ⟨n,m,x⟩ ⟨j,k,y⟩ h
  change tag n (tag m (List.ofFn ((rowField b n m).bits x))) =
    tag j (tag k (List.ofFn ((rowField b j k).bits y))) at h
  obtain ⟨hn,body⟩ := tag_inj _ _ _ _ h
  subst j
  obtain ⟨hm,eq⟩ := tag_inj _ _ _ _ body
  subst k
  have same : x = y := by
    apply (rowField b n m).inj
    have hx := congrArg (fun s : List Bool => (Sequential.pull (rowWidth b n m) (s ++ [])).value) eq
    simp only [Sequential.pull_spec] at hx
    exact hx
  subst y
  rfl

def keyWidth (b : ℕ) := 11*b + 2 + 10*b*(Nat.log 2 (7*b+1)+1)

theorem frame_length {u v : ℕ} (n : u ≤ 3*b) (m : v ≤ 3*b) :
    u+1+(v+1+rowWidth b u v) ≤ keyWidth b := by
  have cap : b+u+v+1 ≤ 7*b+1 := by omega
  simp only [rowWidth,spanBits_eq,fieldWidth,max_eq_left cap]
  let w := Nat.log 2 (7*b+1)+1
  calc
    _ = u + 2*v + 2*b + 2 + (b+3*v)*w := by unfold w; ring
    _ ≤ keyWidth b := by
      unfold keyWidth
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right w (by omega))

theorem key_length (x : State b) (h : Good x) : (encodeKey x).length ≤ keyWidth b := by
  simp only [encodeKey,tag_length,List.length_ofFn]
  exact frame_length h.2.1 h.2.2.1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.tag_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.tag_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.key_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.frame_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.key_length
