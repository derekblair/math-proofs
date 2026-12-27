import URMForestRankCount

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

def positions (v m : ℕ) :=
  List.ofFn (finSumFinEquiv.symm : Fin (v+m) → Token v m)

theorem positions_spec (v m : ℕ) :
    (positions v m).Nodup ∧ (positions v m).toFinset = univ ∧
      (positions v m).length = v+m := by
  let e : Fin (v+m) ≃ Token v m := finSumFinEquiv.symm
  change (List.ofFn e).Nodup ∧ (List.ofFn e).toFinset = univ ∧ (List.ofFn e).length = v+m
  refine ⟨List.nodup_ofFn.mpr e.injective,?_,List.length_ofFn⟩
  ext i
  exact iff_of_true (List.mem_toFinset.mpr (List.mem_ofFn.mpr (e.surjective i))) (mem_univ i)

/-- Parallel counts, one per original position. Even the disabled
targets have counters. Only enabled sources can increment them. -/
def rankArray (a : Token v m → Bool) (z : Token v m → Bus d) :
    Output (Token v m → Bus (d+1)) :=
  let row := fun i => rankCount a z (z i) (positions v m)
  ⟨fun i => (row i).value,∑ i, (row i).gates⟩

def rankPrice (v m d : ℕ) := (v+m)*((v+m)*(6*d+1+5*(d+1)))

theorem rankArray_gates (a : Token v m → Bool) (z : Token v m → Bus d) :
    (rankArray a z).gates = rankPrice v m d := by
  simp only [rankArray,rankCount_gates,(positions_spec v m).2.2,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id,Token,Fintype.card_sum,Fintype.card_fin,rankPrice]

theorem rankArray_spec (a : Token v m → Bool) (r : Token v m → ℕ)
    (fit : ∀ i, r i < 2^d) (room : v+m < 2^(d+1)) (i : Token v m) :
    (rankArray a (fun j => digits d (r j))).value i =
      digits (d+1) (univ.filter (fun j => a j = true ∧ r j < r i)).card := by
  obtain ⟨nd,all,len⟩ := positions_spec v m
  have res := rankCount_spec a r (r i) (positions v m) fit (fit i) nd (len.le.trans_lt room)
  rw [all] at res
  exact res

theorem rank_room {b : ℕ} (hv : v ≤ 7*b+1) (hm : m ≤ 7*b+1) :
    v+m < 2^(depth b+1) := by
  have cap := capacity b
  rw [pow_succ]
  omega

variable {I : Type} [Fintype I] (a : Token v m → Bool) (r : Token v m → ℕ)
  (f : I → Token v m) (inj : Function.Injective f)
  (enabled_iff : ∀ j, a j = true ↔ ∃ i, f i = j)

include inj enabled_iff in
theorem smaller_card (i : I) :
    (univ.filter (fun j => a j = true ∧ r j < r (f i))).card =
      (indexRank (r ∘ f) i).val := by
  change _ = (univ.filter (fun j => r (f j) < r (f i))).card
  symm
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(enabled_iff (f j)).mpr ⟨j,rfl⟩,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ h => inj h
  · intro j hj
    obtain ⟨_,live,lt⟩ := mem_filter.mp hj
    obtain ⟨k,rfl⟩ := (enabled_iff j).mp live
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩

/-- Interpret a bus as a bounded row field. The bound below ensures
that taking the residue never changes the count on a routed output. -/
def readIndex (n : ℕ) (x : Bus d) : Fin (n+1) :=
  ⟨number d x % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

include inj enabled_iff in
theorem readIndex_spec (fit : ∀ i, r i < 2^d) (room : v+m < 2^(d+1)) (i : I) :
    readIndex (Fintype.card I) ((rankArray a (fun j => digits d (r j))).value (f i)) =
      indexRank (r ∘ f) i := by
  have small : (univ.filter (fun j => a j = true ∧ r j < r (f i))).card < 2^(d+1) := by
    apply lt_of_le_of_lt (card_le_univ _)
    simpa only [Token,Fintype.card_sum,Fintype.card_fin] using room
  have eq := smaller_card a r f inj enabled_iff i
  apply Fin.ext
  rw [rankArray_spec a r fit room]
  change number (d+1) (digits (d+1) (univ.filter (fun j => a j = true ∧ r j < r (f i))).card)
    % (Fintype.card I+1) = (indexRank (r ∘ f) i).val
  rw [number_digits _ _ small,eq,
    Nat.mod_eq_of_lt (indexRank (r ∘ f) i).isLt]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.positions_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankArray_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankArray_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rank_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.smaller_card
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readIndex_spec
