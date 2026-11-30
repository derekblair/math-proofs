import Std
namespace NarrowAncestor

def states : List Nat := [1,2,12,13,14,15]
def left : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3
def right : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | _ => 2
def colors (m : Nat) : List Nat :=
  [0,1,2,3].filter fun i => m.testBit i
def fork (x y : Nat) : Nat :=
  ((colors x).flatMap fun a => (colors y).flatMap fun b =>
    [Nat.xor (left a) (right b),Nat.xor (right a) (left b)]).foldl
      (fun acc i => Nat.lor acc (2^i)) 0

theorem table : states.map (fun x => states.map (fork x)) =
  [[1,12,14,15,14,15],[12,2,13,13,15,15],[14,13,15,15,15,15],
   [15,13,15,15,15,15],[14,15,15,15,15,15],[15,15,15,15,15,15]] := by decide

inductive Trail : Nat → List Nat → Nat → Prop
  | nil (n) : Trail n [] n
  | cons {x xs y z} (hy : y ∈ states) (h : Trail (fork x y) xs z) : Trail x (y :: xs) z

def Good (x y : Nat) : Bool :=
  (x == 1 && (y == 1 || y == 2)) ||
  ((x == 12 || x == 13) && y == 2)
def valid (x : Nat) : List Nat → Bool
  | [] => true
  | y::ys => Good x y && valid (fork x y) ys

private theorem finite_pred (x y : Nat) (hx : x ∈ [1,12,13,14,15]) (hy : y ∈ states)
    (hn : fork x y ∈ [1,12,13]) : Good x y = true := by
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with h|h|h|h|h <;> subst x <;>
    rcases hy with h|h|h|h|h|h <;> subst y <;>
    first | decide | exact False.elim ((by decide : ¬ fork _ _ ∈ [1,12,13]) hn)

private theorem predecessor (x y : Nat) (hx : x ∈ [1,12,13,14,15]) (hy : y ∈ states)
    (hn : fork x y ∈ [1,12,13]) : x ∈ [1,12,13] := by
  have h := finite_pred x y hx hy hn
  simp only [Good,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · simp [h]
  · rcases h with h | h <;> simp [h]

private theorem closed (x y : Nat) (hx : x ∈ [1,12,13,14,15]) (hy : y ∈ states) : fork x y ∈ [1,12,13,14,15] := by
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with h|h|h|h|h <;> subst x <;>
    rcases hy with h|h|h|h|h|h <;> subst y <;> decide

theorem trail_backwards (h : Trail x xs z) (hx : x ∈ [1,12,13,14,15]) (hz : z ∈ [1,12,13]) :
    x ∈ [1,12,13] ∧ valid x xs = true := by
  induction h with
  | nil n => exact ⟨hz,rfl⟩
  | @cons x xs y z hy h ih =>
    obtain ⟨hm, hv⟩ := ih (closed x y hx hy) hz
    exact ⟨predecessor x y hx hy hm, by simp [valid,finite_pred x y hx hy hm,hv]⟩

theorem capacity (n : Nat) (hn : 65 ≤ n) (h : 4*n ≤ 256) : False := by omega
theorem three_bound (n : Nat) (h : 3*n ≤ 256) : n ≤ 85 := by omega

#print axioms table
#print axioms trail_backwards
#print axioms capacity
end NarrowAncestor
