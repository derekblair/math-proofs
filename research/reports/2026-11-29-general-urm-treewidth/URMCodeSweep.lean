import URMCodeTape
import URMProducerTags
import URMForestGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset Linker.Producer
variable {I : Type} {p d : ℕ}

/-- Share the digit words across all coordinate blocks. The extra bit
allows the unused last tick even when p is the largest d-bit value. -/
def alphabet (p d : ℕ) : Output (List (Fin (p+1))) :=
  let bank := countWords (p+1) (digits (d+1) 0)
  ⟨bank.value.map (readIndex p),bank.gates⟩

def bankCost (p d : ℕ) := (p+1)*(5*(d+1))

theorem alphabet_eq (fit : p < 2^d) :
    alphabet p d = ⟨indices (p+1),bankCost p d⟩ := by
  have room : 0+(p+1) < 2^(d+1) := by rw [pow_succ]; omega
  rw [alphabet,count_words (p+1) 0 room]
  simp only [List.map_ofFn,indices,bankCost]
  have eq : readIndex p ∘ (fun i : Fin (p+1) => digits (d+1) (0+i.val)) = id := by
    funext i
    have small : i.val < 2^(d+1) := by omega
    apply Fin.ext
    change number (d+1) (digits (d+1) (0+i.val)) % (p+1) = i.val
    rw [zero_add,number_digits _ _ small,Nat.mod_eq_of_lt i.isLt]
  rw [eq] <;> rfl

variable (S : Finset I) (test : I → Output Bool) (ok : ∀ i, (test i).value = true ↔ i ∈ S)

/-- Only the computed bit controls admission. The proof on the positive
branch gives the dependent type expected by the downstream trial. -/
def collectCodes : List I → Output (List ↥S)
  | [] => ⟨[],0⟩
  | i::xs =>
    let t := collectCodes xs
    let z := test i
    ⟨if h : z.value = true then ⟨i,(ok i).mp h⟩ :: t.value else t.value,
      t.gates+z.gates⟩

theorem collect_values (xs : List I) :
    (collectCodes S test ok xs).value.map Subtype.val =
      xs.filter (fun i => (test i).value) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : (test i).value <;> simp [collectCodes,h,ih]

theorem collect_gates (xs : List I) (k : ℕ) (cost : ∀ i, (test i).gates = k) :
    (collectCodes S test ok xs).gates = xs.length*k := by
  induction xs with
  | nil => simp [collectCodes]
  | cons i xs ih => simp only [collectCodes,ih,cost,List.length_cons,Nat.succ_mul]

theorem collect_order [LinearOrder I] (xs : List I) (asc : xs.Pairwise (· < ·))
    (all : ∀ i, i ∈ xs) :
    (collectCodes S test ok xs).value = S.attach.sort (· ≤ ·) := by
  have raw : ((collectCodes S test ok xs).value.map Subtype.val).Pairwise (· < ·) := by
    rw [collect_values]
    exact asc.filter _
  have strict : (collectCodes S test ok xs).value.Pairwise (· < ·) :=
    List.pairwise_map.mp raw
  apply List.Perm.eq_of_pairwise' (strict.imp (fun h => h.le)) (pairwise_sort S.attach (· ≤ ·))
  apply (List.perm_ext_iff_of_nodup (strict.imp (fun h => h.ne)) (sort_nodup _ _)).mpr
  intro i
  have mem : i.val ∈ (collectCodes S test ok xs).value.map Subtype.val := by
    rw [collect_values]
    exact List.mem_filter.mpr ⟨all _,(ok _).mpr i.property⟩
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
  have same : j = i := Subtype.ext eq
  subst j
  exact iff_of_true hj (by simp)

variable {E : Type} [Fintype E] [DecidableEq E] {b q : ℕ}
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))
    (gate : Code (Pins a E) → Output Bool)
    (spec : ∀ c, (gate c).value = true ↔ c ∈ A)

def proposals (d : ℕ) : Output (List (Code (Pins a E)) × ℕ) :=
  let bank := alphabet (Fintype.card (Pins a E)) d
  let cs := product bank.value (layout a f)
  ⟨transfer a f d cs,bank.gates⟩

theorem product_length :
    (product (indices (Fintype.card (Pins a E)+1)) (layout a f)).length =
      Fintype.card (Code (Pins a E)) := by
  letI := codeOrder a f f.surjective
  let xs := product (indices (Fintype.card (Pins a E)+1)) (layout a f)
  obtain ⟨asc,all⟩ := product_spec a f
  have nd : xs.Nodup := asc.imp (fun h => h.ne)
  have full : xs.toFinset = univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr (all i)) (mem_univ _)
  rw [← List.toFinset_card_of_nodup nd,full,card_univ]

theorem proposals_eq (fit : Fintype.card (Pins a E) < 2^d) :
    proposals a f d =
      ⟨(product (indices (Fintype.card (Pins a E)+1)) (layout a f),
        Fintype.card (Code (Pins a E))*(2*((b+q)*d))),bankCost (Fintype.card (Pins a E)) d⟩ := by
  simp only [proposals,alphabet_eq fit,transfer_eq a f fit,product_length]

def sweep (d : ℕ) : Output (List ↥A) :=
  let z := proposals a f d
  let r := collectCodes A gate spec z.value.1
  ⟨r.value,z.gates+r.gates⟩

theorem sweep_eq (fit : Fintype.card (Pins a E) < 2^d)
    (k : ℕ) (cost : ∀ c, (gate c).gates = k) :
    sweep a f A gate spec d =
      ⟨enumerate a f f.surjective A,
        bankCost (Fintype.card (Pins a E)) d + Fintype.card (Code (Pins a E))*k⟩ := by
  letI := codeOrder a f f.surjective
  let xs := product (indices (Fintype.card (Pins a E)+1)) (layout a f)
  obtain ⟨asc,all⟩ := product_spec a f
  have len : xs.length = Fintype.card (Code (Pins a E)) := product_length a f
  have values : (collectCodes A gate spec xs).value = enumerate a f f.surjective A :=
    collect_order A gate spec xs asc all
  have price := collect_gates A gate spec xs k cost
  rw [len] at price
  rw [sweep,proposals_eq a f fit]
  change Output.mk (collectCodes A gate spec xs).value
    (bankCost (Fintype.card (Pins a E)) d + (collectCodes A gate spec xs).gates) = _
  rw [values,price]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.alphabet_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_values
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.proposals_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.sweep_eq
