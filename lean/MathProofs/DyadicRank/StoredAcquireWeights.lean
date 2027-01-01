import MathProofs.DyadicRank.StoredAcquireFrame

/-! Test each signed word once, including negative zero. The weights
stay in the immutable source. The signed run can read them directly
without a second weight buffer or a list of decoded integers. -/
noncomputable section
namespace DyadicRank.StoredAcquire
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open Radix.PrimeTape (splitWord split_concat)
open StoredTraffic (field sign)
open TileController (below below_spec)
open Sieve.Pinned (Rows)
open StoredJet (Site)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load fetch fetch_probes concat_split)
variable {M n p B k : ℕ} {u : Bank}

def good (M : ℕ) (x : Word (bits M+1)) :=
  let t := splitWord (bits M) 1 x
  let a := below (bits M) M t.1.val
  let z := Bits.zeroTest (bits M) t.1.val
  (!a.1 && (!z.1 || decide (t.2.val = 0)),a.2+z.2+4)

theorem good_spec (M : ℕ) (x : Word (bits M+1)) :
    let t := splitWord (bits M) 1 x
    ((good M x).1 = true ↔ t.1.val ≤ M ∧ (t.1.val = 0 → t.2.val = 0)) ∧
      (good M x).2 = bits M+bits M+4 := by
  intro t
  simp only [good,t,below_spec _ _ _ (lt_two_pow M) (splitWord (bits M) 1 x).1.isLt,
    Bits.zeroTest_spec _ (splitWord (bits M) 1 x).1.isLt,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  exact ⟨by omega,trivial⟩

theorem good_field {z : ℤ} (hz : |z| ≤ (M : ℤ)) : (good M (field (bits M) z)).1 = true := by
  rw [Int.abs_eq_natAbs] at hz
  have h := Int.ofNat_le.mp hz
  apply (good_spec M _).1.mpr
  simp only [field,split_concat,narrow_ok _ _ (h.trans_lt (lt_two_pow M))]
  refine ⟨h,fun he => ?_⟩
  rw [sign,ite_eq_right (show ¬ z < 0 by omega)]

def recover (M : ℕ) (x : Word (bits M+1)) : ℤ :=
  let t := splitWord (bits M) 1 x
  if t.2.val = 0 then (t.1.val : ℤ) else -(t.1.val : ℤ)

theorem good_sound (x : Word (bits M+1)) (h : (good M x).1 = true) :
    |recover M x| ≤ (M : ℤ) ∧ field (bits M) (recover M x) = x := by
  let t := splitWord (bits M) 1 x
  have hi : t.1.val ≤ M ∧ (t.1.val = 0 → t.2.val = 0) := (good_spec M x).1.mp h
  have hv : t.2.val < 2 := t.2.isLt
  have ha : (recover M x).natAbs = t.1.val := by
    change (if t.2.val = 0 then (t.1.val : ℤ) else -(t.1.val : ℤ)).natAbs = t.1.val
    split <;> simp
  have hb : sign (recover M x) = t.2 := by
    apply Fin.ext
    change (sign (if t.2.val = 0 then (t.1.val : ℤ) else -(t.1.val : ℤ))).val = t.2.val
    by_cases hz : t.2.val = 0
    · rw [ite_eq_left hz,sign,ite_eq_right (by omega),hz]
    · have hp : t.1.val ≠ 0 := fun he => hz (hi.2 he)
      rw [ite_eq_right hz,sign,ite_eq_left (by omega)]
      change 1 = t.2.val
      omega
  have ht : narrow (bits M) t.1.val = t.1 := Fin.ext (narrow_ok _ _ t.1.isLt)
  rw [Int.abs_eq_natAbs,ha,field,ha,hb,ht]
  exact ⟨Int.ofNat_le.mpr hi.1,concat_split _ _⟩

def validFee (B M : ℕ) :=
  StoredTrie.fee B (bits M+1)+(bits M+bits M+4)+(B+2)

def validate (B M : ℕ) (u : Bank) : ℕ → ℕ → Bool → ℕ → Bool × ℕ
  | 0, _, ok, fee => (ok,fee+1)
  | k+1, i, ok, fee =>
    let a := StoredEdge.back B i (bits M+1)
    let x := fetch (bits M+1) a.1.val u
    let t := good M x.1
    validate B M u k a.1.val (ok && t.1)
      (fee+(StoredHit.port B x.2+a.2+t.2+(B+2)))

theorem validate_spec (hi : k*(bits M+1) < 2^B) (u : Bank) (ok : Bool) (c : ℕ) :
    let r := validate B M u k (k*(bits M+1)) ok c
    (r.1 = true ↔ ok = true ∧ ∀ i < k, (good M (load (bits M+1) (i*(bits M+1)) u)).1 = true) ∧
      r.2 = c+k*validFee B M+1 := by
  induction k generalizing ok c with
  | zero => simp [validate]
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    obtain ⟨ha,hf⟩ := Prod.mk.inj (StoredEdge.back_eq hi)
    let x := load (bits M+1) (k*(bits M+1)) u
    obtain ⟨hv,hp⟩ := ih ((Nat.le_add_right _ _).trans_lt hi) (ok && (good M x).1)
      (c+validFee B M)
    simp only [validate,Nat.succ_mul,ha,hf,fetch_probes]
    have ht : (good M (fetch (bits M+1) (k*(bits M+1)) u).1).2 = bits M+bits M+4 :=
      (good_spec _ _).2
    rw [ht]
    change ((validate B M u k (k*(bits M+1)) (ok && (good M x).1)
      (c+validFee B M)).1 = true ↔ _) ∧ _
    rw [hv,Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · constructor
      · rintro ⟨⟨ho,hx⟩,h⟩
        refine ⟨ho,fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
        · subst i
          exact hx
        · exact h i h'
      · exact fun h => ⟨⟨h.1,h.2 k (Nat.lt_succ_self _)⟩,
          fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩
    · exact hp.trans (by omega)

theorem weights_ok (h : front n p M < 2^B) (rows : Rows n p)
    (hi : StoredTraffic.Image 0 M rows u) (hw : ∀ i, Sieve.small M (rows i)) :
    validate B M u (sites n p) (front n p M) true 0 =
      (true,sites n p*validFee B M+1) := by
  obtain ⟨ha,hc⟩ := validate_spec (k := sites n p) (M := M) h u true 0
  rw [Nat.zero_add] at hc
  refine Prod.ext (ha.mpr ⟨rfl,?_⟩) hc
  intro i hi'
  let j := (StoredBias.locate (n := n) (p := p) ⟨i,hi'⟩).1
  have he := hi.2 j
  have hj : StoredBias.number j = ⟨i,hi'⟩ := StoredBias.number_locate _
  rw [hj,MomentPacked.view,Nat.zero_add] at he
  rw [he]
  exact good_field (hw _ _)

def decoded (n p M : ℕ) (u : Bank) : Rows n p :=
  fun i x => recover M (MomentPacked.view 0 (sites n p) (bits M+1) u (StoredBias.number (i,x)))

theorem weights_sound (h : front n p M < 2^B) (hd : front n p M ≤ u.size)
    (hv : (validate B M u (sites n p) (front n p M) true 0).1 = true) :
    let rows := decoded n p M u
    StoredTraffic.Image 0 M rows u ∧ ∀ i, Sieve.small M (rows i) := by
  have hh := ((validate_spec (k := sites n p) (M := M) h u true 0).1.mp hv).2
  have hs (j : Site n p) :
      |decoded n p M u j.1 j.2| ≤ (M : ℤ) ∧
      field (bits M) (decoded n p M u j.1 j.2) =
        MomentPacked.view 0 (sites n p) (bits M+1) u (StoredBias.number j) := by
    refine good_sound (M := M) (MomentPacked.view 0 (sites n p) (bits M+1) u (StoredBias.number j)) ?_
    simpa only [MomentPacked.view,Nat.zero_add] using hh _ (StoredBias.number j).isLt
  exact ⟨⟨by rw [StoredTraffic.top,Nat.zero_add]; exact hd,fun i => (hs i).2.symm⟩,
    fun i x => (hs (i,x)).1⟩

end DyadicRank.StoredAcquire
