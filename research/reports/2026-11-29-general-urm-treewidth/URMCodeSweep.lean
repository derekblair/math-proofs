import URMCodeCompact
import URMCodeFilter
import URMCodePassing
import URMProducerTags
import URMForestGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest

/-- Keep the three costs separate through the producer. All are
measured on the same execution. -/
structure Tally (α : Type) where
  value : α
  gates : ℕ
  traffic : ℕ
  control : ℕ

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
    (gate : (Fin (b+q) → Bus d) → Output Bool)
    (spec : ∀ c, (gate (fields a f d c)).value = true ↔ c ∈ A)

/-- Reference path through the fuelled generator and framed reader. -/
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

def controlCost (n m : ℕ) := 3*n + m + 3

include spec in
/-- The sorted subtype list is used only to identify the bits. The
screen receives the output of the carry-driven writer directly. -/
theorem screened_eq (fit : Fintype.card (Pins a E) < 2^d) :
    let xs := referenceCodes a f
    let ys := enumerate a f f.surjective A
    screen gate (rawStream a f fit).bits =
      ⟨framed a f d (ys.map Subtype.val),[],(xs.map (fun c => (gate (fields a f d c)).gates)).sum,
        streamSize (b+q) d xs.length,streamSize (b+q) d ys.length,2*xs.length+1⟩ := by
  letI := codeOrder a f f.surjective
  obtain ⟨asc,all⟩ := product_spec a f
  have values :
      (collectCodes A (fun c => gate (fields a f d c)) spec (referenceCodes a f)).value =
        enumerate a f f.surjective A := by
    rw [enumerate_ordered]
    exact collect_order A (fun c => gate (fields a f d c)) spec (referenceCodes a f) asc all
  have keep := collect_values A (fun c => gate (fields a f d c)) spec (referenceCodes a f)
  rw [values] at keep
  have h := screen_eq a f gate (referenceCodes a f) []
  simp only [List.append_nil,← keep,List.length_map] at h
  simp only [rawStream_eq]
  exact h

include spec in
theorem screened_ok (fit : Fintype.card (Pins a E) < 2^d) :
    AdmittedTape a f A d (screen gate (rawStream a f fit).bits).bits := by
  refine ⟨enumerate a f f.surjective A,[],?_⟩
  simp only [screened_eq a f A gate spec fit,List.append_nil]

/-- Neither reader takes fuel. The three meters count Boolean gates,
stream transfers in both directions and single-bit control observations. -/
def sweep (fit : Fintype.card (Pins a E) < 2^d) : Tally (List ↥A) :=
  let w := rawStream a f fit
  let z := screen gate w.bits
  let r := readPassing a f A fit z.bits (screened_ok a f A gate spec fit)
  ⟨r.codes,w.gates+z.gates,(w.writes+z.reads)+(z.writes+r.reads),
    w.control+z.control+r.control⟩

theorem sweep_eq (fit : Fintype.card (Pins a E) < 2^d)
    (k : ℕ) (cost : ∀ z, (gate z).gates = k) :
    sweep a f A gate spec fit =
      ⟨enumerate a f f.surjective A,
        clockCost (b+q) d (Fintype.card (Code (Pins a E))) + Fintype.card (Code (Pins a E))*k,
        streamTraffic (b+q) d (Fintype.card (Code (Pins a E))) A.card,
        controlCost (Fintype.card (Code (Pins a E))) A.card⟩ := by
  have out := screened_eq a f A gate spec fit
  have reader := readPassing_eq a f A fit (enumerate a f f.surjective A) [] _
    (screened_ok a f A gate spec fit) (by simp only [out,List.append_nil])
  have len : (referenceCodes a f).length = Fintype.card (Code (Pins a E)) :=
    product_length a f
  have size := (enumeration a f f.surjective A).2.2
  have tests := test_sum (fun c => gate (fields a f d c)) (referenceCodes a f) k
    (fun c => cost (fields a f d c))
  simp only [sweep,reader]
  simp only [out]
  simp only [rawStream_eq,tests,len,size,streamTraffic,controlCost,two_mul]
  congr 1 <;> omega

end CodeGen
end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.alphabet_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_values
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.collect_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.product_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.proposals_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screened_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screened_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.sweep_eq
