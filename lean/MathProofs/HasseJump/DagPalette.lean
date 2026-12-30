import MathProofs.HasseJump.DagOrder

/-! # Three banks of numbered colour profiles

Read the successor mask first, least significant bit first. The low
trit of a name identifies the spare bank or one of the two children.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Binary (Word)
open Dag (Label Profile width)
variable {k : ℕ}

def mask (s : Finset (Fin k)) : Word :=
  (List.finRange k).map fun i => decide (i ∈ s)

def bits (a : Profile (Fin k)) : Word := mask a.2.1 ++ mask a.2.2

def tag : Option Bool → ℕ
  | none => 0
  | some b => 1+b.toNat

def pack (k i v b : ℕ) := 3*(i+k*v)+b

def code (a : Label (Fin k)) := pack k a.2.1.val (Binary.value (bits a.2)) (tag a.1)

private theorem mask_injective : Function.Injective (@mask k) := by
  intro s t e
  ext i
  have hi : i.val < (mask s).length := by simp [mask]
  have hj : i.val < (mask t).length := by simp [mask]
  have h := congrArg (fun l : Word => l.getD i.val false) e
  change (mask s).getD i.val false = (mask t).getD i.val false at h
  rw [getD_of_lt _ hi,getD_of_lt _ hj] at h
  simp only [mask,List.getElem_map,List.getElem_finRange] at h
  exact ⟨fun m => of_decide_eq_true (h.symm.trans (decide_eq_true m)),
    fun m => of_decide_eq_true (h.trans (decide_eq_true m))⟩

private theorem value_inj {x y : Word} (len : x.length = y.length)
    (h : Binary.value x = Binary.value y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      have l : x.length = y.length := Nat.succ.inj len
      cases b <;> cases c <;> simp only [Binary.value,Bool.toNat_true,Bool.toNat_false] at h <;>
        first | (exfalso; omega) | exact congrArg (List.cons _) (ih l (by omega))

theorem bits_length (a : Profile (Fin k)) : (bits a).length = k+k := by
  simp [bits,mask]

theorem bits_lt (a : Profile (Fin k)) : Binary.value (bits a) < 4^k := by
  have h := Binary.low_lt (bits a) (k+k)
  rw [Binary.low,List.take_of_length_le (bits_length a).le,pow_add,← mul_pow] at h
  exact h

private theorem radix {i j a b : ℕ} (hi : i < k) (hj : j < k)
    (e : i+k*a = j+k*b) : i = j ∧ a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_left k (show a+1 ≤ b from h)
    rw [Nat.mul_succ] at this
    omega
  · subst b
    exact ⟨Nat.add_right_cancel e,rfl⟩
  · have := Nat.mul_le_mul_left k (show b+1 ≤ a from h)
    rw [Nat.mul_succ] at this
    omega

theorem tag_lt (a : Option Bool) : tag a < 3 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

theorem tag_injective : Function.Injective tag := by
  intro a b
  cases a with
  | none =>
    cases b with
    | none => decide
    | some y => cases y <;> decide
  | some x =>
    cases b with
    | none => cases x <;> decide
    | some y => cases x <;> cases y <;> decide

theorem bank (a : Label (Fin k)) : code a % 3 = tag a.1 := by
  have := tag_lt a.1
  unfold code pack
  omega

theorem code_injective : Function.Injective (@code k) := by
  intro a b h
  have t : tag a.1 = tag b.1 := by rw [← bank a,← bank b,h]
  have eq : a.2.1.val + k * Binary.value (bits a.2) = b.2.1.val + k * Binary.value (bits b.2) := by
    unfold code pack at h
    omega
  obtain ⟨base,v⟩ := radix a.2.1.isLt b.2.1.isLt eq
  have w := value_inj ((bits_length a.2).trans (bits_length b.2).symm) v
  unfold bits at w
  obtain ⟨up,down⟩ := List.append_inj' w (by simp [mask])
  exact Prod.ext (tag_injective t) (Prod.ext (Fin.ext base)
    (Prod.ext (mask_injective up) (mask_injective down)))

def index (a : Label (Fin k)) : Fin (width k) :=
  ⟨code a,by
    have b := tag_lt a.1
    have i := a.2.1.isLt
    have v := Nat.mul_le_mul_left k (show Binary.value (bits a.2)+1 ≤ 4^k from bits_lt a.2)
    rw [Nat.mul_succ] at v
    rw [code,pack,width,Nat.mul_assoc]
    omega⟩

theorem index_injective : Function.Injective (@index k) :=
  fun a b h => code_injective (show code a = code b from congrArg Fin.val h)

end HasseJump.Clique.Slots.Syntax.Shortcut
