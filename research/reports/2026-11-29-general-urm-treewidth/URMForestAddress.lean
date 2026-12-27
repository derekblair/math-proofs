import URMForestRankRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {n d : ℕ}

theorem mask_size (s : Finset (Fin n)) : s.card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ s

def padIndex (s : Finset (Fin n)) (i : Fin s.card) : Fin n :=
  ⟨i.val,i.isLt.trans_le (mask_size s)⟩

/-- The i-th enabled name has exactly i enabled predecessors. The
bijection uses the order on the original names, even across gaps. -/
theorem earlier_names (s : Finset (Fin n)) (i : Fin s.card) :
    (s.filter (fun j => j.val < (s.orderEmbOfFin rfl i).val)).card = i.val := by
  let f : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl
  let embedIndex : Fin i.val → Fin s.card := fun j => ⟨j.val,j.isLt.trans i.isLt⟩
  have count : (univ : Finset (Fin i.val)).card =
      (s.filter (fun j => j.val < (f i).val)).card := by
    refine Finset.card_bij (fun j _ => f (embedIndex j)) ?_ ?_ ?_
    · intro j _
      exact mem_filter.mpr ⟨s.orderEmbOfFin_mem rfl (embedIndex j),
        f.strictMono (show embedIndex j < i from j.isLt)⟩
    · intro j _ k _ h
      exact Fin.ext (congrArg Fin.val (f.injective h))
    · intro j hj
      obtain ⟨mem,lt⟩ := mem_filter.mp hj
      let k := (s.orderIsoOfFin rfl).symm ⟨j,mem⟩
      have hk : f k = j := URMForestLift.Reduction.Output.unindex s ⟨j,mem⟩
      have small : k < i := by
        by_contra! h
        have bad : f i ≤ j := (f.monotone h).trans_eq hk
        exact (not_lt_of_ge bad) lt
      exact ⟨⟨k.val,small⟩,mem_univ _,hk⟩
  rw [card_univ,Fintype.card_fin] at count
  exact count.symm

def maskBits (s : Finset (Fin n)) (i : Fin n) := decide (i ∈ s)

/-- The last target n is a sentinel for the length. An endpoint
word or a constant name can drive the same circuit. -/
def belowWord (a : Fin n → Bool) (x : Bus d) :=
  rankCount a (fun i => digits d i.val) x (indices n)

def belowPrice (n d : ℕ) := n*(6*d+1+5*(d+1))

theorem belowWord_gates (a : Fin n → Bool) (x : Bus d) :
    (belowWord a x).gates = belowPrice n d := by
  simp only [belowWord,rankCount_gates,indices,List.length_ofFn,belowPrice]

theorem belowWord_spec (s : Finset (Fin n)) (fit : n < 2^d) (x : ℕ) (hx : x ≤ n) :
    (belowWord (maskBits s) (digits d x)).value =
      digits (d+1) (s.filter (fun j => j.val < x)).card := by
  have nd : (indices n).Nodup := List.nodup_ofFn.mpr (fun _ _ h => h)
  have room : (indices n).length < 2^(d+1) := by
    rw [indices,List.length_ofFn,pow_succ]
    omega
  have eq : (indices n).toFinset.filter (fun i => maskBits s i = true ∧ i.val < x) =
      s.filter (fun j => j.val < x) := by
    ext j
    simp only [mem_filter,List.mem_toFinset,index_mem,true_and,maskBits,decide_eq_true_eq]
  unfold belowWord
  rw [rankCount_spec (maskBits s) (fun i => i.val) x (indices n)
    (fun i => i.isLt.trans fit) (hx.trans_lt fit) nd room,eq]

theorem belowWord_size (s : Finset (Fin n)) (fit : n < 2^d) :
    (belowWord (maskBits s) (digits d n)).value = digits (d+1) s.card := by
  have eq : s.filter (fun j => j.val < n) = s := by
    ext j
    rw [mem_filter,and_iff_left j.isLt]
  rw [belowWord_spec s fit n le_rfl,eq]

theorem belowWord_at (s : Finset (Fin n)) (fit : n < 2^d) (i : Fin s.card) :
    (belowWord (maskBits s) (digits d (s.orderEmbOfFin rfl i).val)).value =
      digits (d+1) i.val := by
  rw [belowWord_spec s fit _ (s.orderEmbOfFin rfl i).isLt.le,earlier_names]

def addresses (d : ℕ) (a : Fin n → Bool) : Output ((Fin n → Bus (d+1)) × Bus (d+1)) :=
  let z := fun i : Fin n => belowWord a (digits d i.val)
  let len := belowWord a (digits d n)
  ⟨(fun i => (z i).value,len.value),(∑ i, (z i).gates)+len.gates⟩

def addressPrice (n d : ℕ) := (n+1)*belowPrice n d

theorem addresses_gates (d : ℕ) (a : Fin n → Bool) :
    (addresses d a).gates = addressPrice n d := by
  simp only [addresses,belowWord_gates,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    Fintype.card_fin,addressPrice,Nat.add_mul,Nat.one_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.mask_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.earlier_names
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.belowWord_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.belowWord_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.belowWord_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.belowWord_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.addresses_gates
