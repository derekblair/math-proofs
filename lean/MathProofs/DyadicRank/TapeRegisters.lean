import MathProofs.DyadicRank.TapeWords
import MathProofs.DyadicRank.FlatWords

/-! The register layout is fixed by the finite index type. Each write
updates one bounded word. On a reverse step both increments use the old
destination adjoint but the second reads the file left by the first. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena
variable {I : Type} [Fintype I] {b q : ℕ}

def read (a : Array (Word b)) (i : I) : ℕ :=
  (a[(Fintype.equivFin I i).val]?.getD (narrow b 0)).val

def pack (b : ℕ) (x : I → ℕ) : Array (Word b) :=
  Array.ofFn fun k => narrow b (x ((Fintype.equivFin I).symm k))

def set (a : Array (Word b)) (j : I) (v : ℕ) : Array (Word b) :=
  a.setIfInBounds (Fintype.equivFin I j).val (narrow b v)

def Matches (a : Array (Word b)) (x : I → ZMod q) : Prop :=
  a.size = Fintype.card I ∧ read a = Words.regs x

theorem pack_spec [NeZero q] (hq : q ≤ 2^b) (x : I → ZMod q) :
    Matches (pack b (Words.regs x)) x := by
  refine ⟨by simp [pack],?_⟩
  funext i
  simp only [read,pack,Array.getElem?_ofFn,dite_eq_left (Fintype.equivFin I i).isLt,
    Option.getD_some,Fin.eta,Equiv.symm_apply_apply]
  exact narrow_ok b _ ((x i).val_lt.trans_le hq)

variable {a : Array (Word b)} {x u : I → ZMod q}

theorem Matches.address (ha : Matches a x) (i : I) :
    (Fintype.equivFin I i).val < a.size := by
  rw [ha.1]
  exact (Fintype.equivFin I i).isLt

theorem Matches.read_val (ha : Matches a x) (i : I) : read a i = (x i).val :=
  congrFun ha.2 i

theorem Matches.set [DecidableEq I] [NeZero q] (ha : Matches a x) (hq : q ≤ 2^b)
    (j : I) (v : ZMod q) : Matches (Ram.set a j v.val) (Function.update x j v) := by
  refine ⟨by rw [Ram.set,Array.size_setIfInBounds,ha.1],?_⟩
  funext i
  change read (Ram.set a j v.val) i = (Function.update x j v i).val
  by_cases h : i = j
  · subst i
    simp [read,Ram.set,Array.getElem?_setIfInBounds,ha.address j,
      narrow_ok b v.val (v.val_lt.trans_le hq)]
  · have hn : (Fintype.equivFin I i).val ≠ (Fintype.equivFin I j).val :=
      fun he => h ((Fintype.equivFin I).injective (Fin.ext he))
    rw [Function.update_of_ne h,read,Ram.set,Array.getElem?_setIfInBounds,ite_eq_left (ha.address j)]
    split
    · omega
    · exact ha.read_val i

def inc (q : ℕ) (a : Array (Word b)) (i : I) (z : ℕ) :=
  let w := Bits.plus b q (read a i) z
  (set a i w.1,w.2)

def propagate (q : ℕ) (a : Array (Word b)) (j i k : I) (s t : ℕ) :=
  let y := inc q (set a j 0) i s
  let z := inc q y.1 k t
  (z.1,y.2+z.2)

def pop (q : ℕ) (a : Array (Word b)) : Frame I ℕ → Array (Word b) × ℕ
  | .clear j => (set a j 0,0)
  | .add j i k =>
    let g := read a j
    propagate q a j i k g g
  | .mul j i k x y =>
    let g := read a j
    let r := Bits.times b q y b g
    let s := Bits.times b q x b g
    let t := propagate q a j i k r.1 s.1
    (t.1,r.2+s.2+t.2)

variable [DecidableEq I] [NeZero q]

theorem inc_spec (ha : Matches a u) (hq : q ≤ 2^b) (i : I) (z : ZMod q) :
    Matches (inc q a i z.val).1 (bump u i z) ∧ (inc q a i z.val).2 = 2*(b+1) := by
  rw [inc,ha.read_val,Bits.plus_spec b hq]
  exact ⟨ha.set hq i (u i+z),rfl⟩

theorem propagate_spec (ha : Matches a u) (hq : q ≤ 2^b) (j i k : I) (s t : ZMod q) :
    let w := propagate q a j i k s.val t.val
    Matches w.1 (bump (bump (Function.update u j 0) i s) k t) ∧
      w.2 = 2*(b+1)+2*(b+1) := by
  have hc : Matches (set a j 0) (Function.update u j 0) := by
    simpa only [ZMod.val_zero] using ha.set hq j 0
  obtain ⟨hy,cy⟩ := inc_spec hc hq i s
  obtain ⟨hz,cz⟩ := inc_spec hy hq k t
  exact ⟨hz,congrArg₂ Nat.add cy cz⟩

theorem pop_spec (ha : Matches a u) (hq : q ≤ 2^b) (e : Frame I (ZMod q)) :
    Matches (pop q a (Words.frame e)).1 (restore u e).1 ∧
      (pop q a (Words.frame e)).2 ≤ 2*Words.price b := by
  cases e with
  | clear j =>
    refine ⟨?_,Nat.zero_le _⟩
    simpa only [Words.frame,pop,restore,ZMod.val_zero] using ha.set hq j 0
  | add j i k =>
    have h := propagate_spec ha hq j i k (u j) (u j)
    simp only [Words.frame,pop,ha.read_val,restore]
    refine ⟨h.1,h.2.trans_le ?_⟩
    unfold Words.price
    omega
  | mul j i k x y =>
    have h := propagate_spec ha hq j i k (y*u j) (x*u j)
    simp only [Words.frame,pop,ha.read_val,Bits.times_spec b hq,restore]
    refine ⟨h.1,?_⟩
    rw [h.2]
    unfold Words.price Bits.productCost
    omega

end DyadicRank.Tape.Ram
