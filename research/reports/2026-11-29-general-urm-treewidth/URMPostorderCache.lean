import URMPostorderCompact

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

variable {b : ℕ}

/-- A cache hit needs only mixed-radix unpacking. Cut predicates and
canonicalization were performed when writing the word. -/
def restoreKey (i : Address b) : State b :=
  match readCandidate i with
  | none => key (initial b)
  | some c => ⟨c.1.val,c.2.1.val,c.2.2⟩

theorem restoreKey_locate {s : State b} (h : Good s) : restoreKey (locate s) = s := by
  rcases s with ⟨n,m,x⟩
  rw [restoreKey,locate,dite_eq_left ⟨h.2.1,h.2.2.1⟩,read_pack]

def saveAddress (i : Address b) : Job (Address b) :=
  let x := inspectAddress i
  ⟨locate x.out,x.trials⟩

def cache (b : ℕ) := tabulate (addressOrder b) saveAddress
def cacheBits (b : ℕ) := 2^stateBits b * stateBits b
def cacheCodec (b : ℕ) : Codec (Address b → Address b) (cacheBits b) :=
  Codec.addressed (stateBits b) (Codec.word (stateBits b))

theorem cache_out (b : ℕ) :
    (restoreKey ∘ (cache b).out) = (tabulate (addressOrder b) inspectAddress).out := by
  funext i
  rw [Function.comp_apply,cache,tabulate_out,tabulate_out,saveAddress]
  exact restoreKey_locate (sanitize_good _)

theorem cache_trials (b : ℕ) :
    (cache b).trials = (tabulate (addressOrder b) inspectAddress).trials := by
  simp only [cache,tabulate,Vector.getElem_ofFn,saveAddress]

def fromCache (f : Address b → Address b) : Job (CompactLibrary b) :=
  tabulate (kindOrder b) (makeCompact (restoreKey ∘ f))

def cached (b : ℕ) : Job (Address b × CompactLibrary b) :=
  let keys := cache b
  let banks := fromCache keys.out
  let root := key (initial b)
  ⟨(locate root,banks.out),keyPrice root + keys.trials + banks.trials⟩

theorem cached_eq (b : ℕ) : cached b = compactFactory b := by
  simp only [cached,fromCache,cache_out,cache_trials,compactFactory]

theorem cache_le (b : ℕ) : cacheBits b ≤ compactBits b := by
  have one : 1 ≤ 2^stateBits b := Nat.succ_le_of_lt (by positivity)
  have extra (k : ℕ) (h : 1 ≤ k) (x : ℕ) : x ≤ k*x :=
    le_mul_of_one_le_left (Nat.zero_le _) h
  unfold cacheBits compactBits
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (extra _ (by unfold kinds; omega) _)
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  apply le_trans _ (extra _ one _)
  apply le_trans _ (extra _ (by unfold branches; omega) _)
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.restoreKey_locate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cacheCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cache_out
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cache_trials
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cached_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cache_le
