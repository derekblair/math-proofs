import MathProofs.DyadicRank.Barrel
import MathProofs.DyadicRank.PrimeOverlay

/-! A fixed-distance shift register for screened primes. Store q-1
in b bits, reserving zero for the stop signal. The direction selects
one of two fixed wirings, with no address or variable shift. -/
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {b L q : ℕ}

def code (b q : ℕ) : Word b × ℕ :=
  let r := Barrel.subtractWord (b+1) q 1
  (narrow b r.1.val,r.2)

theorem code_spec (hp : q.Prime) (hq : q ≤ 2^b) :
    (code b q).1.val = q-1 ∧ (code b q).2 = b+1 ∧ 0 < q-1 ∧ q-1 < 2^b := by
  have := hp.two_le
  have ht : q < 2^(b+1) := by rw [pow_succ]; omega
  rw [code,Barrel.subtractWord_spec ht (show 1 ≤ q by omega)]
  change (narrow b (narrow (b+1) (q-1)).val).val = q-1 ∧ _
  rw [narrow_ok _ _ (show q-1 < 2^(b+1) by omega),narrow_ok _ _ (show q-1 < 2^b by omega)]
  exact ⟨rfl,rfl,by omega,by omega⟩

/-- One direction wire per selector. During a pop the high inputs are zero. -/
def bank (rev : Bool) (u : Word L) (d : Word b) : Word L :=
  if rev then Barrel.down b u else narrow L (d.val + 2^b*u.val)

def insertCell (b : ℕ) (u : Word L) (q : ℕ) := bank false u (code b q).1
def popCell (b : ℕ) (u : Word L) := bank true u (narrow b 0)
def lowCell (b : ℕ) (u : Word L) := narrow b u.val

theorem pop_val (b : ℕ) (u : Word L) : (popCell b u).val = u.val / 2^b :=
  Barrel.down_val b u

/-- The first carry tests for a nonzero cell. The second adder
retains its carry as part of the prime, including when q = 2^b. -/
def sense (b : ℕ) (u : Word L) :=
  let z := Bits.adc b (lowCell b u).val (2^b-1) 0
  (decide (2^b ≤ z.1),z.2)

def recover (b : ℕ) (u : Word L) := Bits.adc b (lowCell b u).val 0 1

theorem sense_spec (b : ℕ) (u : Word L) :
    sense b u = (decide (0 < (lowCell b u).val),b) := by
  have ht : 0 < 2^b := by positivity
  rw [sense,Bits.adc_spec b _ _ _ (lowCell b u).isLt (by omega) (by decide)]
  have hc : 2^b ≤ (lowCell b u).val + (2^b-1) + 0 ↔ 0 < (lowCell b u).val := by omega
  exact Prod.ext (decide_eq_decide.mpr hc) rfl

theorem recover_spec (b : ℕ) (u : Word L) :
    recover b u = ((lowCell b u).val+1,b) := by
  rw [recover,Bits.adc_spec b _ _ _ (lowCell b u).isLt (by positivity) (by decide),
    Nat.add_zero]

/-- Reference contents only. The reverse loop never reads qs or i. -/
def packed (b : ℕ) (qs : List ℕ) (i : ℕ) :=
  (qs.take i).foldl (fun u q => (q-1) + 2^b*u) 0

def atPrefix (b L : ℕ) (qs : List ℕ) (i : ℕ) := narrow L (packed b qs i)

variable {qs : List ℕ} {i : ℕ}

theorem packed_succ (b : ℕ) (hi : i < qs.length) :
    packed b qs (i+1) = (qs[i]-1) + 2^b*packed b qs i := by
  simp only [packed,List.take_succ_eq_append_getElem hi,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem packed_lt (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (i : ℕ) (hi : i ≤ qs.length) : packed b qs i < 2^(b*i) := by
  induction i with
  | zero => simp [packed]
  | succ i ih =>
    have hm := List.getElem_mem (show i < qs.length from hi)
    rw [packed_succ b hi,show b*(i+1) = b+b*i by ring]
    exact Overlay.block_lt (code_spec (h _ hm) (hb _ hm)).2.2.2 (ih (Nat.le_of_lt hi))

theorem empty (b L : ℕ) (qs : List ℕ) : sense b (atPrefix b L qs 0) = (false,b) := by
  rw [sense_spec]
  simp [lowCell,atPrefix,packed,narrow]

theorem read_succ (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hi : i < qs.length) (hl : b*(i+1) ≤ L) :
    let u := atPrefix b L qs (i+1)
    sense b u = (true,b) ∧ recover b u = (qs[i],b) ∧
      popCell b u = atPrefix b L qs i ∧ (popCell b u).val < u.val := by
  intro u
  have hm := List.getElem_mem hi
  obtain ⟨_,_,hp,hd⟩ := code_spec (h _ hm) (hb _ hm)
  have hv : u.val = packed b qs (i+1) := narrow_ok _ _
    ((packed_lt h hb (i+1) hi).trans_le (Nat.pow_le_pow_right (by decide) hl))
  have he := (Nat.div_mod_unique (by positivity : 0 < 2^b)).mpr
    (And.intro (packed_succ b hi).symm hd)
  have hx : (lowCell b u).val = qs[i]-1 := by
    change u.val % 2^b = _
    rw [hv,he.2]
  have hy : (popCell b u).val = packed b qs i := by rw [pop_val,hv,he.1]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [sense_spec,hx,decide_eq_true hp]
  · rw [recover_spec,hx,Nat.sub_add_cancel (by omega : 1 ≤ qs[i])]
  · exact Fin.ext (hy.trans (narrow_ok L _ (hy.symm.trans_lt (popCell b u).isLt)).symm)
  · rw [hy,hv,packed_succ b hi]
    have := Nat.le_mul_of_pos_left (packed b qs i) (by positivity : 0 < 2^b)
    omega

end DyadicRank.Radix.PrimeTape.Shift
