import FiveBitCodec
import ClosureProofCompute

namespace MarkedTreeCut.FivePalette

def packed (b : Branch (Fin 5)) : Set (Fin 256) :=
  {p | decodeCode p ∈ profile b}

theorem packed_leaf_code : ∀ m : Fin 5,
  (encodeCode (projection (pointFlux m sA))).val=(if m.val=4 then 0 else 1 <<< m.val) := by decide

theorem packed_leaf (m : Fin 5) :
    packed (.leaf m)={encodeCode (projection (pointFlux m sA))} := by
  ext p
  change (decodeCode p ∈ profile (.leaf m)) ↔ _
  rw [projected_leaf]
  constructor
  · intro h
    have e : decodeCode p=projection (pointFlux m sA) := h
    have hh := congrArg encodeCode e
    rw [code_right] at hh
    exact hh
  · intro h
    have hh : p=encodeCode (projection (pointFlux m sA)) := h
    rw [hh,code_left]
    rfl

open TripodClosurePure in
theorem left_code (q : Fin 4→Color) : (encodeCode (map4 Lmap q)).val =
    left (encodeCode q).val := by
  rw [code_L,left]

open TripodClosurePure in
theorem right_code (q : Fin 4→Color) : (encodeCode (map4 Rmap q)).val =
    right (encodeCode q).val := by
  rw [code_R,right]

open TripodClosurePure in
theorem swap_code (q : Fin 4→Color) : (encodeCode (map4 swapMap q)).val =
    tau (encodeCode q).val := by
  rw [code_tau,tau]

/-- This is the literal specification for the packed color fork before
the row-bitset implementation or table pruning. -/
theorem packed_fork (x y : Branch (Fin 5)) (p : Fin 256) :
    p∈packed (.fork x y) ↔
      ∃ a ∈ packed x, ∃ b ∈ packed y,
        let z := TripodClosurePure.left a.val ^^^ TripodClosurePure.right b.val
        p.val=z ∨ p.val=TripodClosurePure.tau z := by
  change decodeCode p ∈ profile (.fork x y) ↔ _
  rw [normalized_fork]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    refine ⟨encodeCode a,?_,encodeCode b,?_,?_⟩
    · change decodeCode (encodeCode a)∈profile x
      rwa [code_left]
    · change decodeCode (encodeCode b)∈profile y
      rwa [code_left]
    · rcases h with h|h
      · have e := congrArg (fun x => (encodeCode x).val) h
        simp only [code_right,code_xor,left_code,right_code] at e
        exact Or.inl e
      · have e := congrArg (fun x => (encodeCode x).val) h
        simp only [code_right,swap_code,code_xor,left_code,right_code] at e
        exact Or.inr e
  · rintro ⟨a,ha,b,hb,h⟩
    refine ⟨decodeCode a,ha,decodeCode b,hb,?_⟩
    rcases h with h|h
    · left
      have e : encodeCode (decodeCode p) =
        encodeCode (map4 Lmap (decodeCode a)+map4 Rmap (decodeCode b)) := by
        apply Fin.ext
        rw [code_right,code_xor,left_code,right_code,code_right,code_right]
        exact h
      have he := congrArg decodeCode e
      rwa [code_left,code_left] at he
    · right
      have e : encodeCode (decodeCode p) =
        encodeCode (map4 swapMap (map4 Lmap (decodeCode a)+map4 Rmap (decodeCode b))) := by
        apply Fin.ext
        rw [code_right,swap_code,code_xor,left_code,right_code,code_right,code_right]
        exact h
      have hs := congrArg decodeCode e
      rwa [code_left,code_left] at hs

theorem zero_join_iff_packed_intersection (x y : Branch (Fin 5)) :
    ProfileFits x y sA 0 ↔ ∃ p, p∈packed x ∧ p∈packed y := by
  rw [zero_join_iff_profile_intersection]
  constructor
  · rintro ⟨a,ha,hb⟩
    refine ⟨encodeCode a,?_,?_⟩
    · change decodeCode (encodeCode a)∈profile x
      rwa [code_left]
    · change decodeCode (encodeCode a)∈profile y
      rwa [code_left]
  · rintro ⟨a,ha,hb⟩
    exact ⟨decodeCode a,ha,hb⟩

#print axioms packed_leaf_code
#print axioms packed_fork
#print axioms zero_join_iff_packed_intersection
end MarkedTreeCut.FivePalette
