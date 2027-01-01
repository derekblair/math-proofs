import MathProofs.DyadicRank.MomentVisit

/-! Controller for the local width of an oriented rectangle. The header
supplies the width of a length field. Reuse a comparison carry for each
maximum and the two regime decisions. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
open TileController (below below_spec power power_spec)
variable {V K : Type}

def largest (L : ℕ) : Rect V K → ℕ × ℕ
  | [] => (1,0)
  | z :: zs =>
    let h := largest L zs
    let g := below L h.1 z.length
    (if g.1 then z.length else h.1,h.2+g.2)

theorem largest_spec (L : ℕ) (a : Rect V K) (h : span a < 2^L) :
    largest L a = (span a,a.length*L) := by
  induction a with
  | nil => simp [largest,span]
  | cons z a ih =>
    rw [span,max_lt_iff] at h
    simp only [largest,ih h.2,below_spec L _ _ h.2 h.1,decide_eq_true_eq,
      span,List.length_cons,Nat.succ_mul]
    split
    next he => rw [max_eq_left he.le]
    next he => rw [max_eq_right (le_of_not_gt he)]

def selectWidth (n R j : ℕ) := n.size + R.size*(j+1)

def selectFee (n R j : ℕ) :=
  let L := selectWidth n R j
  j*L + j/2*(2*L*L) + L + L

theorem selectFee_mono (n : ℕ) {R R' j j' : ℕ} (hr : R ≤ R') (hj : j ≤ j') :
    selectFee n R j ≤ selectFee n R' j' := by
  have h : selectWidth n R j ≤ selectWidth n R' j' :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.size_le_size hr) (Nat.succ_le_succ hj)) _
  dsimp only [selectFee]
  gcongr

/-- First output true means reconstruction. The second is the tile
side for the selected operation. Skip trivial cuts during evaluation. -/
def choose (n S : ℕ) (a : Rect V K) :=
  let L := selectWidth n (span a) a.length
  let r := largest L a
  let z := power L r.1 (a.length/2)
  let x := below L S r.1
  let y := below L S z.1
  (y.1,if y.1 then (if x.1 then S else r.1) else z.1,r.2+z.2+x.2+y.2)

theorem choose_spec (n S : ℕ) (a : Rect V K) (h : S ≤ n) :
    let R := span a
    let k := a.length/2
    choose n S a = (decide (S < R^k),if S < R^k then min S R else R^k,
      selectFee n R a.length) := by
  let L := selectWidth n (span a) a.length
  have hn : S < 2^L := h.trans_lt ((Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  have hr : 1 ≤ span a := (span_spec a).1
  have hu : span a ^ (a.length+1) < 2^L := by
    have hz := Nat.pow_lt_pow_left (Nat.lt_size_self (span a)) (Nat.succ_ne_zero a.length)
    rw [← pow_mul] at hz
    exact hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hv : span a < 2^L := by
    have he := Nat.pow_le_pow_right hr (show 1 ≤ a.length+1 by omega)
    rw [pow_one] at he
    exact he.trans_lt hu
  have hw : span a ^ (a.length/2) < 2^L :=
    (Nat.pow_le_pow_right hr (by omega : a.length/2 ≤ a.length+1)).trans_lt hu
  have hm : (if S < span a then S else span a) = min S (span a) := by
    split
    next e => exact (min_eq_left e.le).symm
    next e => exact (min_eq_right (le_of_not_gt e)).symm
  unfold L at hn hv hw
  simp only [choose,largest_spec _ a hv,power_spec _ _ _ hr hw,
    below_spec _ _ _ hn hv,below_spec _ _ _ hn hw,decide_eq_true_eq,hm,selectFee]

/-- Run the actual side and mode returned by the word controller. -/
def selected {q : ℕ} (n B : ℕ) (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) :=
  let S := s.card+t.card
  let k := a.length/2
  let z := choose n S a
  let d := z.2.1
  let val := if a.length < 2 then (blockT 1 u v a s t).val
    else if S ≤ 1 then 0
    else if z.1 then reconstruct n B d s t u v a
    else grouped n B d s t u v (a.take k) (a.drop k)
  (val,z.2.2)

theorem selected_eq {q : ℕ} (n B : ℕ) (s t : Finset V) (u v : V → ZMod q)
    (a : Rect V (ZMod q)) (hs : s.card+t.card ≤ n) :
    selected n B s t u v a =
      ((cross n B s t u v a).1,selectFee n (span a) a.length) := by
  simp only [selected,choose_spec n _ a hs,decide_eq_true_eq,cross]
  split_ifs <;> rfl

/-- Reserve both controller calls on every padded split. Read only
the length headers of the two lists of strips. -/
def controls {I : Type} (n : ℕ) (ks : List I) :
    (d : ℕ) → (I → Store V K d) → ℕ
  | 0, _ => 0
  | d+1, a =>
    controls n ks d (fun i => (a i).ll) + controls n ks d (fun i => (a i).rr) +
    selectFee n (span (ks.map fun i => (a i).lr)) ks.length +
    selectFee n (span (ks.map fun i => (a i).rl)) ks.length

theorem controls_le {I : Type} (n : ℕ) (ks : List I) (d : ℕ) (a : I → Store V K d)
    {R : ℕ} (hr : 1 ≤ R) (ha : ∀ i ∈ ks, Fits R d (a i)) :
    controls n ks d a ≤ 2*(2^d-1)*selectFee n R ks.length := by
  induction d with
  | zero => simp [controls]
  | succ d ih =>
    have hx := ih (fun i => (a i).ll) (fun i hi => (ha i hi).2.2.1)
    have hy := ih (fun i => (a i).rr) (fun i hi => (ha i hi).2.2.2)
    have hg (f : I → Strip V K) (hf : ∀ i ∈ ks, (f i).length ≤ R) :
        selectFee n (span (ks.map f)) ks.length ≤ selectFee n R ks.length := by
      refine selectFee_mono n ?_ le_rfl
      refine (span_le _).mpr ⟨hr,?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact hf i hi
    rw [controls]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx hy)
      (hg (fun i => (a i).lr) (fun i hi => (ha i hi).1)))
        (hg (fun i => (a i).rl) (fun i hi => (ha i hi).2.1))).trans_eq ?_
    have ht : 2*(2^(d+1)-1) = 2*(2^d-1)+2*(2^d-1)+2 := by
      have : 0 < (2:ℕ)^d := by positivity
      rw [pow_succ]
      omega
    rw [ht]
    ring

end DyadicRank.MomentGrid
