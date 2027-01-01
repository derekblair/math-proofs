import MathProofs.HasseJump.PacketDepth

/-! # Codes whose size is polynomial in depth

The degree may increase with the nesting of a type. The type stays
fixed for the entire reduction, even when the target's declared size
measure does not control its code.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param
open HasseJump.Clique.Verifier.PacketDepth

def DepthCode (A : Type) [Code A] : Prop :=
  PolyIn csize (fun x : A => depth (enc x))

namespace DepthCode
variable {A B : Type} [Code A] [Code B]

theorem bool : DepthCode Bool :=
  (PolyIn.const 2).mono csize_bool_le

theorem fin (n : ℕ) : DepthCode (Fin n) :=
  (PolyIn.const n).mono fun i => i.isLt

theorem recode (h : DepthCode B) (f : A → B) (code : ∀ x, enc x = enc (f x)) :
    DepthCode A := by
  obtain ⟨c,e,b⟩ := h
  refine ⟨c,e,fun x => ?_⟩
  dsimp only
  rw [csize,code]
  exact b (f x)

theorem pair (ha : DepthCode A) (hb : DepthCode B) : DepthCode (A × B) := by
  let scale := fun x : A × B => depth (enc x)
  have l : PolyIn (fun x : A × B => depth (enc x.1)) scale :=
    PolyIn.self.mono fun x => left (enc x.1) (enc x.2)
  have r : PolyIn (fun x : A × B => depth (enc x.2)) scale :=
    PolyIn.self.mono fun x => right (enc x.1) (enc x.2)
  have a := PolyIn.comp (f := Prod.fst) ha l
  have b := PolyIn.comp (f := Prod.snd) hb r
  exact (a.add b).add (PolyIn.const 1)

theorem member {a : A} {xs : List A} (ha : a ∈ xs) : depth (enc a) ≤ depth (enc xs) := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [enc_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact left _ _
    · exact (ih h).trans (right _ _)

theorem list (h : DepthCode A) : DepthCode (List A) := by
  obtain ⟨c,e,b⟩ := h
  let scale := fun xs : List A => depth (enc xs)
  have len : PolyIn (fun xs : List A => xs.length) scale := PolyIn.self.mono list_depth
  have each : PolyIn (fun xs => c * (scale xs+1)^e) scale := ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun xs => ?_
  rw [csize_list]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact sum_map_le_of_mem (v := csize) fun a ha =>
    (b a).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ (member ha)) e))

end DepthCode
end HasseJump.WeightedCNF
