import URMPostorderGraphForestTrial

/-!
Enumerate all rank functions in radix order, including ties and gaps.
A visit may reject the function. Reserve one independent choice for
inactive introduction. Filtering preserves the order of successful
visits, including repeated output keys.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.ForestPins
open ForestTrial
variable {b n r R : Nat}

def rank (r : Nat) : (n : Nat) → (Fin n → Fin (r+1)) → Nat
  | 0,_ => 0
  | n+1,f => (f 0).val + (r+1)*rank r n (fun i => f i.succ)

def unrank (r : Nat) : (n : Nat) → Nat → Fin n → Fin (r+1)
  | 0,_ => Fin.elim0
  | n+1,k => fun
    | ⟨0,_⟩ => ⟨k % (r+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    | ⟨i+1,h⟩ => unrank r n (k/(r+1)) ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem digits (f : Fin n → Fin (r+1)) : rank r n f < (r+1)^n ∧
    unrank r n (rank r n f) = f := by
  induction n with
  | zero => exact ⟨by simp [rank],funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨lt,eq⟩ := ih (fun i => f i.succ)
    have small := (f 0).isLt
    rw [rank]
    constructor
    · rw [Nat.pow_succ,Nat.mul_comm _ (r+1)]
      have h := Nat.mul_le_mul_left (r+1) lt
      rw [Nat.mul_succ] at h
      omega
    · funext i
      rcases i with ⟨_ | i,_⟩
      · apply Fin.ext
        simp only [unrank,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
        rfl
      · simp only [unrank,Nat.add_mul_div_left _ _ (Nat.succ_pos r),
          Nat.div_eq_of_lt small,Nat.zero_add,eq]
        rfl

theorem ordinal (k : Nat) (h : k < (r+1)^n) :
    rank r n (unrank r n k) = k := by
  induction n generalizing k with
  | zero => rw [Nat.pow_zero] at h; rw [rank]; omega
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    change k%(r+1) + (r+1)*rank r n (unrank r n (k/(r+1))) = k
    rw [ih _ (Nat.div_lt_of_lt_mul h),Nat.mod_add_div]

abbrev Pins (n : Nat) := Fin n → Fin (n+1)

def orders (n : Nat) : List (Pins n) :=
  (List.range ((n+1)^n)).map (unrank n n)

theorem exhaustive (n : Nat) :
    (orders n).length = (n+1)^n ∧ (orders n).Nodup ∧ ∀ f, f ∈ orders n := by
  rw [orders,List.length_map,List.length_range]
  refine ⟨rfl, List.pairwise_map.mpr (List.nodup_range.imp_of_mem ?_),?_⟩
  · intro i j hi hj ne eq
    have e := congrArg (rank n n) eq
    rw [ordinal i (List.mem_range.mp hi),ordinal j (List.mem_range.mp hj)] at e
    exact ne e
  · intro f
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (digits f).1,(digits f).2⟩

theorem size (le : n ≤ 7*b+1) : (n+1)^n + 1 ≤ count b := by
  rw [count,Nat.add_comm 1]
  exact Nat.succ_le_succ (Nat.le_trans (Nat.pow_le_pow_left (by omega : n+1 ≤ 7*b+2) _)
    (Nat.pow_le_pow_right (by omega) le))

abbrev Entry (b R : Nat) := ForestKey.Key b × BitVec R

def proposals (le : n ≤ 7*b+1) (inactive : Option (Entry b R))
    (emit : Pins n → Option (Entry b R)) : Offers b R :=
  ⟨inactive.toList ++ (orders n).filterMap emit,by
    rw [List.length_append]
    have h := List.length_filterMap_le emit (orders n)
    rw [(exhaustive n).1] at h
    exact Nat.le_trans (by cases inactive <;> simp only [Option.toList,List.length_nil,
      List.length_cons] <;> omega) (size le)⟩

theorem accepts (le : n ≤ 7*b+1) (inactive : Option (Entry b R))
    (emit : Pins n → Option (Entry b R)) (x : Entry b R) :
    x ∈ (proposals le inactive emit).val ↔ inactive = some x ∨ ∃ f, emit f = some x := by
  simp [proposals,List.mem_filterMap,(exhaustive n).2.2]

end URMBitRun.Graph.ForestPins

#print axioms URMBitRun.Graph.ForestPins.digits
#print axioms URMBitRun.Graph.ForestPins.ordinal
#print axioms URMBitRun.Graph.ForestPins.exhaustive
#print axioms URMBitRun.Graph.ForestPins.size
#print axioms URMBitRun.Graph.ForestPins.accepts
