import URMCodeCompact
import URMProducerTags
import URMForestGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest

/-- Keep Boolean gates and bit transfers as separate counters through
the producer. Both are measured on the same list of actual outputs. -/
structure Tally (α : Type) where
  value : α
  gates : ℕ
  traffic : ℕ

namespace CodeGen
open Finset Linker.Producer
variable {I : Type} {p d : ℕ}

/-- Reference digit bank for the list product. The extra bit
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

/-- The generator takes only activity wires followed by constant enables.
The equivalence is needed for readback, not for running the counter. -/
theorem layout_mask :
    (positions b q).map (live a) = (layout a f).map Option.isSome := by
  have eq : Option.isSome ∘ coordinate a f = live a := by
    funext x
    cases x with
    | inl i => cases h : a i <;> simp [coordinate,live,h]
    | inr e => rfl
  rw [layout,List.map_map,eq]

def proposals (d : ℕ) : Output (List (Code (Pins a E)) × ℕ) :=
  let z := generate d ((positions b q).map (live a))
  ⟨ship a f z.value,z.gates⟩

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
        2*streamSize (b+q) d (Fintype.card (Code (Pins a E)))),
        clockCost (b+q) d (Fintype.card (Code (Pins a E)))⟩ := by
  have run := generate_spec (layout a f) (layout_nodup a f) (pinList_spec a f).2.2
    fit (product_length a f)
  have width : (layout a f).length = b+q := by
    rw [layout,List.length_map,(positions_spec b q).2.2]
  simp only [proposals,layout_mask a f,run,width,ship_eq a f fit,product_length]

def streamTraffic (h d n m : ℕ) := 2*streamSize h d n + 2*streamSize h d m

/-- Preserve the read and write count separately from Boolean gates. -/
def meteredSweep (fit : Fintype.card (Pins a E) < 2^d) : Output (List ↥A × ℕ) :=
  let z := proposals a f d
  let r := collectCodes A gate spec z.value.1
  let y := compact a f A fit r.value
  ⟨(y.1,z.value.2+y.2),z.gates+r.gates⟩

theorem meteredSweep_eq (fit : Fintype.card (Pins a E) < 2^d)
    (k : ℕ) (cost : ∀ c, (gate c).gates = k) :
    meteredSweep a f A gate spec fit =
      ⟨(enumerate a f f.surjective A,streamTraffic (b+q) d (Fintype.card (Code (Pins a E))) A.card),
        clockCost (b+q) d (Fintype.card (Code (Pins a E))) + Fintype.card (Code (Pins a E))*k⟩ := by
  letI := codeOrder a f f.surjective
  let xs := product (indices (Fintype.card (Pins a E)+1)) (layout a f)
  obtain ⟨asc,all⟩ := product_spec a f
  have len : xs.length = Fintype.card (Code (Pins a E)) := product_length a f
  have values : (collectCodes A gate spec xs).value = enumerate a f f.surjective A :=
    collect_order A gate spec xs asc all
  have price := collect_gates A gate spec xs k cost
  rw [len] at price
  have outLen := (enumeration a f f.surjective A).2.2
  simp only [meteredSweep,proposals_eq a f fit,compact_eq,streamTraffic]
  unfold xs at values price
  rw [values,price,outLen]

def sweep (fit : Fintype.card (Pins a E) < 2^d) : Tally (List ↥A) :=
  let r := meteredSweep a f A gate spec fit
  ⟨r.value.1,r.gates,r.value.2⟩

theorem sweep_eq (fit : Fintype.card (Pins a E) < 2^d)
    (k : ℕ) (cost : ∀ c, (gate c).gates = k) :
    sweep a f A gate spec fit =
      ⟨enumerate a f f.surjective A,
        clockCost (b+q) d (Fintype.card (Code (Pins a E))) + Fintype.card (Code (Pins a E))*k,
        streamTraffic (b+q) d (Fintype.card (Code (Pins a E))) A.card⟩ := by
  simp only [sweep,meteredSweep_eq a f A gate spec fit k cost]

end CodeGen
end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.alphabet_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_values
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.layout_mask
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.proposals_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.meteredSweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.sweep_eq
