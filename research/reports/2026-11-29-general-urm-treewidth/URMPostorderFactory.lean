import URMPostorderTrials

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {α β : Type} {n b d w : ℕ}

/-- A separate counter for exhaustive predicate trials. It carries
no assumption about the time to enumerate or test one assignment. -/
structure Job (α : Type) where
  out : α
  trials : ℕ

def tabulate (e : α ≃ Fin n) (f : α → Job β) : Job (α → β) :=
  let cells := Vector.ofFn fun i => f (e.symm i)
  ⟨fun a => (cells[(e a).val]).out, ∑ i : Fin n, cells[i.val].trials⟩

theorem tabulate_out (e : α ≃ Fin n) (f : α → Job β) (a : α) :
    (tabulate e f).out a = (f a).out := by simp [tabulate]

theorem tabulate_le (e : α ≃ Fin n) (f : α → Job β) {c : ℕ}
    (h : ∀ x, (f x).trials ≤ c) : (tabulate e f).trials ≤ n*c := by
  simp only [tabulate,Vector.getElem_ofFn,Fin.eta]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i : Fin n => fun _ => h (e.symm i)))

def addressOrder (b : ℕ) : Address b ≃ Fin (2^stateBits b) :=
  ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩

section
local instance : FinEnum Bool := FinEnum.ofList [false,true] (by intro x; cases x <;> simp)

def kindOrder (b : ℕ) : Kind b ≃ Fin (kinds b) :=
  FinEnum.equiv.trans (finCongr (FinEnum.card_eq_fintypeCard.trans (kinds_eq b)))
end

/-- Account for the whole key domain by arithmetic, without generating
a list of permutation pairs merely in order to count them. -/
def keyPrice (u : State b) :=
  radix b u.1 u.2.1 * (u.1.factorial * u.2.1.factorial)

theorem keyPrice_eq : @keyPrice b = @keyTrials b := by
  funext u
  unfold keyPrice keyTrials
  rw [Fintype.card_prod,Fintype.card_congr (rowRank b u.1 u.2.1),Fintype.card_fin,
    Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]

def inspectAddress (i : Address b) : Job (State b) :=
  let c := readCandidate i
  let u := sanitize b c
  ⟨u,1 + screening b c + keyPrice u⟩

def stripeJob (d w : ℕ) (k : Kind b) (u v : State b) :
    Job (Fin (branches b) → Slot b d w) :=
  let xs := seeds u v k
  let words := xs.map (seedWord (directory b) d w)
  ⟨padded (branches b) words,seedVisits u v k * (1 + cutLimit b) + charge xs keyPrice⟩

def makeImage (d w : ℕ) (f : Address b → State b) (k : Kind b) : Job (Image b d w) :=
  let z := tabulate (addressOrder b) fun i =>
    tabulate (addressOrder b) fun j => stripeJob d w k (f i) (f j)
  let mode := match seedMode k with
    | .start => (false,false)
    | .one => (false,true)
    | .two a => (true,a)
  ⟨(mode,z.out),z.trials⟩

theorem makeImage_out (k : Kind b) :
    (makeImage d w resolve k).out = library (directory b) d w k := by
  rw [library,← seedBank_eq]
  refine Prod.ext rfl ?_
  funext i j
  simp only [makeImage,tabulate_out]
  rfl

theorem makeImage_le (k : Kind b) :
    (makeImage d w resolve k).trials ≤ 2^stateBits b * (2^stateBits b * rowLimit b) := by
  simp only [makeImage]
  refine tabulate_le _ _ ?_
  intro i
  refine tabulate_le _ _ ?_
  intro j
  rw [stripeJob,keyPrice_eq]
  exact seedTrials_le _ _ _ ((directory b).good i) ((directory b).good j)

/-- Decode all addresses once. Share this table between both
operands and across all kinds. The root is compiled separately. -/
def factory (b d w : ℕ) : Job (Address b × Library b d w) :=
  let keys := tabulate (addressOrder b) inspectAddress
  let banks := tabulate (kindOrder b) (makeImage d w keys.out)
  let root := key (initial b)
  ⟨(locate root,banks.out),keyPrice root + keys.trials + banks.trials⟩

def factoryLimit (b : ℕ) :=
  keyLimit b + 2^stateBits b * lookupLimit b +
    kinds b * (2^stateBits b * (2^stateBits b * rowLimit b))

theorem keys_eq : (tabulate (addressOrder b) inspectAddress).out = resolve := by
  funext i
  rw [tabulate_out]
  rfl

theorem factory_out (b d w : ℕ) :
    (factory b d w).out = (locate (key (initial b)),library (directory b) d w) := by
  refine Prod.ext rfl ?_
  funext k
  simp only [factory,keys_eq,tabulate_out,makeImage_out]

theorem factory_le (b d w : ℕ) : (factory b d w).trials ≤ factoryLimit b := by
  simp only [factory,keys_eq,keyPrice_eq,factoryLimit]
  refine Nat.add_le_add (Nat.add_le_add (key_bound _ (initial_good _)) (tabulate_le _ _ ?_))
    (tabulate_le _ _ makeImage_le)
  intro i
  rw [inspectAddress,keyPrice_eq]
  exact resolution_le i

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.tabulate_out
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.tabulate_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.kindOrder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.keyPrice_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.makeImage_out
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.makeImage_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.factory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.factory_out
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.factory_le
