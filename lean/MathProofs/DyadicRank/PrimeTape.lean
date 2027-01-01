import MathProofs.DyadicRank.CountCursor

/-! A forward writer for screened primes. The source supplies one
prime and a list tag at a time. A proof of primality accompanies
each cell in Prop, so the consumer needs no primality test. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots Cache.Slots.Deferred
variable {L t : ℕ}

abbrev Entry := {q : ℕ // Nat.Prime q}

structure Buffer (L : ℕ) where
  data : Array Entry
  pos : Word L
  cost : ℕ

def values (a : Array Entry) := a.toList.map Subtype.val

def fetch (a : Array Entry) (i : ℕ) : Entry :=
  a[i]?.getD ⟨2,Nat.prime_two⟩

theorem fetch_eq {a : Array Entry} {qs : List ℕ} (h : values a = qs)
    (i : ℕ) (hi : i < qs.length) : i < a.size ∧ (fetch a i).val = qs[i] := by
  subst qs
  have ha : i < a.size := by simpa [values] using hi
  exact ⟨ha,by simp only [fetch,Array.getElem?_eq_getElem ha,Option.getD_some,
    values,List.getElem_map,Array.getElem_toList]⟩

/-- The prime can equal 2^b, unlike a residue modulo that prime. -/
def writeRate (b L : ℕ) := (b+1)+transfer L (b+1)+L+1

def push (b : ℕ) (a : Buffer L) (q : Entry) : Buffer L :=
  let j := advance L a.pos.val 1
  ⟨a.data.push q,j.1,a.cost+((b+1)+transfer L (b+1)+j.2+1)⟩

def write (b : ℕ) : (qs : List ℕ) → (∀ q ∈ qs, q.Prime) → Buffer L → Buffer L
  | [], _, a => ⟨a.data,a.pos,a.cost+1⟩
  | q::qs, h, a =>
    write b qs (fun p hp => h p (List.mem_cons_of_mem _ hp))
      (push b a ⟨q,h q List.mem_cons_self⟩)

theorem write_spec (b : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime)
    (a : Buffer L) (hs : a.pos.val+qs.length < 2^L) :
    let v := write b qs h a
    values v.data = values a.data ++ qs ∧ v.pos.val = a.pos.val+qs.length ∧
      v.cost = a.cost+qs.length*writeRate b L+1 := by
  induction qs generalizing a with
  | nil => simp [write]
  | cons q qs ih =>
    rw [List.length_cons] at hs
    let u := push b a ⟨q,h q List.mem_cons_self⟩
    have hj := advance_spec (L := L) (x := a.pos.val) (y := 1) (by omega)
    have hp : u.pos.val = a.pos.val+1 := hj.2
    have hc : u.cost = a.cost+writeRate b L := by
      simp only [u,push,hj.1,writeRate]
    obtain ⟨hd,he,ht⟩ := ih (fun p hm => h p (List.mem_cons_of_mem _ hm)) u (by rw [hp]; omega)
    rw [write]
    refine ⟨hd.trans ?_,he.trans ?_,ht.trans ?_⟩
    · simp [u,push,values]
    · rw [hp,List.length_cons]
      omega
    · rw [hc,List.length_cons,Nat.succ_mul]
      omega

def pack (b t : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :=
  write b qs h (L := cursorWidth t) ⟨Array.emptyWithCapacity t,narrow _ 0,0⟩

/-- At every prefix the next push address equals the number of
occupied slots. The writer's final tag test costs one even at zero. -/
theorem pack_spec (b : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length ≤ t) :
    let v := pack b t qs h
    values v.data = qs ∧ v.data.size = qs.length ∧ v.pos.val = qs.length ∧
      v.cost = qs.length*writeRate b (cursorWidth t)+1 := by
  let L := cursorWidth t
  let a : Buffer L := ⟨Array.emptyWithCapacity t,narrow L 0,0⟩
  have hz : a.pos.val = 0 := narrow_ok L 0 (by positivity)
  have hf : t < 2^L := (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨hd,hp,hc⟩ := write_spec b qs h a (by rw [hz,zero_add]; exact ht.trans_lt hf)
  have he : values (write b qs h a).data = qs := by simpa [a,values] using hd
  rw [hz,zero_add] at hp
  have hs : (write b qs h a).data.size = qs.length := by
    simpa [values] using congrArg List.length he
  have hw : (write b qs h a).cost = qs.length*writeRate b L+1 :=
    hc.trans (congrArg (· + 1) (Nat.zero_add _))
  exact ⟨he,hs,hp,hw⟩

theorem pack_space (b : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime)
    (ht : qs.length = t) (hb : ∀ q ∈ qs, q ≤ 2^b) :
    let v := pack b t qs h
    v.data.size * (b+1) = t*(b+1) ∧ v.pos.val = t ∧
    ∀ i < t, i < v.data.size ∧ i < 2^cursorWidth t ∧ (fetch v.data i).val < 2^(b+1) := by
  obtain ⟨hd,hs,hp,_⟩ := pack_spec b qs h ht.le
  refine ⟨congrArg (· * (b+1)) (hs.trans ht),hp.trans ht,?_⟩
  intro i hi
  have hq : i < qs.length := hi.trans_eq ht.symm
  obtain ⟨ha,he⟩ := fetch_eq hd i hq
  have hf : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  refine ⟨ha,hi.trans hf,?_⟩
  have hu := hb qs[i] (List.getElem_mem hq)
  rw [he,pow_succ]
  have : 0 < 2^b := by positivity
  omega

/-- Adding the all-ones word tests for a nonempty stack and
computes the preceding address in the very same adder. -/
def retreat (i : Word L) : Option (Word L) × ℕ :=
  let z := Bits.adc L i.val (2^L-1) 0
  (if z.1 < 2^L then none else some (narrow L z.1),z.2)

theorem retreat_zero (i : Word L) (hi : i.val = 0) : retreat i = (none,L) := by
  have hp : 0 < 2^L := by positivity
  have hm : 2^L-1 < 2^L := by omega
  rw [retreat,Bits.adc_spec L _ _ 0 i.isLt hm (by decide)]
  simp only [hi,zero_add,add_zero,ite_eq_left hm]

theorem retreat_succ (i : Word L) (j : ℕ) (hi : i.val = j+1) :
    retreat i = (some (narrow L j),L) := by
  have hp : 0 < 2^L := by positivity
  have hm : 2^L-1 < 2^L := by omega
  have he : i.val+(2^L-1)+0 = j+2^L := by omega
  have hn : ¬ j+2^L < 2^L := by omega
  have hw : narrow L (j+2^L) = narrow L j := Fin.ext (Nat.add_mod_right _ _)
  simp only [retreat,Bits.adc_spec L _ _ 0 i.isLt hm (by decide),he,ite_eq_right hn,hw]

end DyadicRank.Radix.PrimeTape
