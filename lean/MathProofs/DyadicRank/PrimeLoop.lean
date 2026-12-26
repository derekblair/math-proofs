import MathProofs.DyadicRank.PrimeTape
import MathProofs.DyadicRank.RadixWorkspace

/-! Drain the prime array from high to low addresses. Each successful
carry consumes one prime and immediately updates the CRT registers.
Only the proof refers to the original tail-first recursion. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots Cache.Slots.Deferred
variable {W : Type} {L : ℕ}

abbrev Acc (W : Type) := (State × ℕ) × W

def initial (w : W) : Acc W := ((⟨1,0,0⟩,0),w)

def consumeOne (b k B : ℕ) (f : WorkingOracle W) (q : Entry) (s : Acc W) : Acc W :=
  let y := f q.val q.property s.2
  ((step b k B q.val y.1.1 s.1.1,y.1.2+s.1.2),y.2)

def readRate (b L : ℕ) := transfer L (b+1)+L+1

def drain (b k B : ℕ) (f : WorkingOracle W) (a : Array Entry) :
    ℕ → Word L → Acc W → ℕ → Acc W × ℕ
  | 0, _, s, cost => (s,cost)
  | fuel+1, i, s, cost =>
    let j := retreat i
    match j.1 with
    | none => (s,cost+(j.2+1))
    | some u =>
      drain b k B f a fuel u (consumeOne b k B f (fetch a u.val) s)
        (cost+(transfer L (b+1)+j.2+1))

/-- At a suffix boundary, continue for the remaining attempts.
The array need only agree on this suffix. -/
theorem drain_split (b k B : ℕ) (f : WorkingOracle W) (a : Array Entry)
    (w : W) (cost : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime)
    (start rest : ℕ) (i : Word L) (hi : i.val = start+qs.length)
    (hr : ∀ j (hj : j < qs.length), (fetch a (start+j)).val = qs[j]) :
    drain b k B f a (qs.length+rest) i (initial w) cost =
      drain b k B f a rest (narrow L start) (consumeWith b k B f w qs h)
        (cost+qs.length*readRate b L) := by
  induction qs generalizing start rest with
  | nil =>
    have he : i = narrow L start := by
      have hz : i.val = start := by simpa using hi
      exact Fin.ext (hz.trans (narrow_ok L start (hz.symm.trans_lt i.isLt)).symm)
    simp only [List.length_nil,zero_add,he,consumeWith,initial,zero_mul,add_zero]
  | cons q qs ih =>
    have ht : ∀ p ∈ qs, Nat.Prime p := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hs : start+1 < 2^L := by
      rw [List.length_cons] at hi
      have := i.isLt
      omega
    have hu : i.val = start+1+qs.length := by rw [List.length_cons] at hi; omega
    have hv : ∀ j (hj : j < qs.length), (fetch a (start+1+j)).val = qs[j] := by
      intro j hj
      rw [show start+1+j = start+(j+1) by omega]
      exact hr (j+1) (Nat.succ_lt_succ hj)
    have hq : fetch a start = ⟨q,h q List.mem_cons_self⟩ :=
      Subtype.ext (hr 0 (Nat.succ_pos _))
    have hc : cost+qs.length*readRate b L+readRate b L =
        cost+(q::qs).length*readRate b L := by
      rw [List.length_cons,Nat.succ_mul,Nat.add_assoc]
    have hf : (q::qs).length+rest = qs.length+(rest+1) := by rw [List.length_cons]; omega
    rw [hf,ih ht (start+1) (rest+1) hu hv,drain]
    simp only [retreat_succ _ start (narrow_ok L (start+1) hs),
      narrow_ok L start (by omega),hq,consumeOne,consumeWith]
    exact congrArg (drain b k B f a rest (narrow L start)
      (consumeWith b k B f w (q::qs) h)) hc

def fee (b t : ℕ) :=
  let L := cursorWidth t
  t*writeRate b L+1+t*readRate b L+(L+1)

theorem fee_eq (b t : ℕ) :
    fee b t = 3*(t*b)+4*(t*cursorWidth t)+7*t+cursorWidth t+2 := by
  unfold fee writeRate readRate transfer
  ring

/-- The count comes from the request, so sizing never traverses qs. -/
def sweep (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :=
  let u := pack b t qs h
  drain b k B f u.data (t+1) u.pos (initial w) u.cost

theorem sweep_eq (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) :
    sweep b k B t f w qs h = (consumeWith b k B f w qs h,fee b t) := by
  subst t
  let u := pack b qs.length qs h
  obtain ⟨hd,_,hp,hc⟩ := pack_spec b qs h le_rfl
  have hi : u.pos.val = 0+qs.length := hp.trans (Nat.zero_add _).symm
  have hr : ∀ j (hj : j < qs.length), (fetch u.data (0+j)).val = qs[j] := by
    intro j hj
    rw [zero_add]
    exact (fetch_eq hd j hj).2
  have hz := narrow_ok (cursorWidth qs.length) 0 (by positivity)
  have hcost : u.cost = qs.length*writeRate b (cursorWidth qs.length)+1 := hc
  dsimp only [sweep]
  rw [drain_split b k B f u.data w u.cost qs h 0 1 u.pos hi hr,drain]
  simp only [retreat_zero _ hz,hcost,fee]

def generateTape (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (f : WorkingOracle W) (w : W) :=
  let ps := σ.run D (requests B)
  let z := sweep b k B (requests B) f w ps.1 (certified σ D B hd)
  let s := z.1
  let t := Wide.finish k B s.1.1.value
  ((t.1,s.1.2+(s.1.1.columns+t.2)+ps.2+z.2),s.2)

theorem generateTape_spec (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    {f : WorkingOracle W} {u : Oracle} {ok : W → Prop} (hf : Refines ok f u)
    {w : W} (hw : ok w) :
    let z := generateTape σ D hd b k B f w
    let y := generate σ D hd b k B u
    z.1 = (y.1,y.2+fee b (requests B)) ∧ ok z.2 := by
  have hl : (σ.run D (requests B)).1.length = requests B := by
    rw [(σ.spec D _).1]
    exact (moduli_spec D B hd).1
  have he := sweep_eq b k B (requests B) f w _ (certified σ D B hd) hl
  obtain ⟨hs,ho⟩ := consumeWith_spec b k B hf hw _ (certified σ D B hd)
  constructor
  · simp only [generateTape,generate,he,hs]
  · simpa only [generateTape,he] using ho

end DyadicRank.Radix.PrimeTape
