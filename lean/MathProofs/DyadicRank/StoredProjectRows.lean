import MathProofs.DyadicRank.StoredOrderPlace
import MathProofs.DyadicRank.StoredProjectResult

/-! Pack the two sorted support files and supply the selector on
the merge output. Neither hit count is an input. The later calls
reuse the preceding sort buffers. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def fromRows (q n x a src basis names dst w : ℕ) (t : Shore) (b : Bank) :=
  let u := Sort.collect t x src dst w b
  let p := dst+w*u.count
  let v := Sort.place t a basis names p w u.bank
  let l : Frame := ⟨a,v.count,p,w⟩
  let z := solve q n x u.count dst l v.bank
  (u.count,v.count,z.1,u.probes+v.probes+z.2)

def peak (dst m x : ℕ) (l : Frame) :=
  max (Sort.endSort dst l.w m) (max (Sort.high l) (line l x))

def budget (x m v u : ℕ) (l : Frame) :=
  Sort.fee l.w x v m + (Sort.fee l.w l.a u l.m + l.a*(3*l.w)) + cost x m l

variable {N : Rows} {t : Shore} {xs : List ℕ} {src basis names dst w n q : ℕ}
  {b : Bank} [Fact q.Prime]

structure Resident (N : Rows) (xs ys : List ℕ) (src basis names dst w : ℕ) (b : Bank) : Prop where
  original : Packed src w b (Emit.serial N xs)
  selected : Packed basis w b (Emit.serial N ys)
  identifiers : Packed names w b ys
  before : src+w*(Emit.serial N xs).length ≤ dst
  rowsEnd : basis+w*(Emit.serial N ys).length ≤ dst
  namesEnd : names+w*ys.length ≤ dst

set_option maxHeartbeats 1200000 in
theorem fromRows_spec (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (d : ℕ)
    (hw : q ≤ 2^w) (hk : t.2*xs.length ≤ 2^w)
    (hp : Resident N xs (merge N (pick q) t d xs).chosen src basis names dst w b)
    (hr : peak dst (keys N t xs).length xs.length
      (frame N t xs (merge N (pick q) t d xs).chosen dst w) ≤ b.size) :
    let ys := (merge N (pick q) t d xs).chosen
    let l := frame N t xs ys dst w
    let m := (keys N t xs).length
    let A := panel (ZMod q) n N t xs
    let B : Matrix (Fin l.a) (Fin n) (ZMod q) := panel (ZMod q) n N t ys
    let z := fromRows q n xs.length ys.length src basis names dst w t b
    z.1 = m ∧ z.2.1 = l.m ∧ l.a = A.rank ∧
      decode q xs.length l z.2.2.1 * B = A ∧ Matches l.base w l.m z.2.2.1 B ∧
      Window dst (peak dst m xs.length l) b z.2.2.1 ∧
      z.2.2.2 ≤ budget xs.length m (volume N xs) (volume N ys) l := by
  intro ys l m A B
  let top := peak dst m xs.length l
  have h₁ : Sort.endSort dst w m ≤ top := le_max_left ..
  have h₂ : Sort.high l ≤ top := le_trans (le_max_left ..) (le_max_right ..)
  have h₃ : line l xs.length ≤ top := le_trans (le_max_right ..) (le_max_right ..)
  have hl : dst ≤ l.base := Nat.le_add_right ..
  have hy : Basis (ZMod q) n N t xs ys := (merge_rank (q := q) hd hn ht d).1
  have ha : ys.length ≤ xs.length := hy.distinct.length_le_of_subset hy.subset
  obtain ⟨eu,hu,wu,cu⟩ := Sort.collect_spec hk hp.original hp.before (h₁.trans hr)
  have hys := hp.selected.keep wu (.inl hp.rowsEnd)
  have hnames := hp.identifiers.keep wu (.inl hp.namesEnd)
  obtain ⟨ev,hv,wv,cv⟩ := Sort.place_spec ((Nat.mul_le_mul_left _ ha).trans hk) hys hnames
    (hp.rowsEnd.trans hl) (hp.namesEnd.trans hl) (h₂.trans (hr.trans_eq wu.size.symm))
  have ho := hu.keep wv (.inl (by rw [orderedKeys,List.length_mergeSort]; exact le_rfl))
  obtain ⟨he,hf,hg,wz,cz⟩ := factor_bank hd hn ht d hw ho hv
    (h₃.trans (hr.trans_eq (wv.size.trans wu.size).symm))
  unfold fromRows
  dsimp only
  rw [show l.base = dst+w*(keys N t xs).length from rfl] at ev
  rw [eu,ev]
  exact ⟨rfl,rfl,he,hf,hg,((wu.widen le_rfl h₁).trans (wv.widen hl h₂)).trans
    (wz.widen hl h₃),Nat.add_le_add (Nat.add_le_add cu cv) cz⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
