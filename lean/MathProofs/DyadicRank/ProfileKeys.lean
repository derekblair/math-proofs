import MathProofs.DyadicRank.ProfileClasses

/-! Stable selection in a fixed coordinate order. Keep only active
pins whose role is its own representative. No duplicate removal or
enumeration of a quotient is needed to produce the list. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Sieve Finset
open Route (Input)
open Sieve.Pinned (Rows Role)
variable {n p M : ℕ}

def rowKey (M : ℕ) (w : Rows n p) : Role p → Role p
  | .inl a => .inl a
  | .inr i => .inr (leader M w i)

theorem rowKey_entry (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (j : Role p) (x : Fin n) :
    Pinned.entry N w j x = Pinned.entry N w (rowKey M w j) x := by
  cases j with
  | inl => rfl
  | inr i => exact Pinned.entry_middle_cross N w i _ (leader_cross hw i) x

theorem rowKey_fixed {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : (profileGuard M w).1 = true) (j : Role p) :
    rowKey M w (rowKey M w j) = rowKey M w j := by
  cases j with
  | inl => rfl
  | inr i => exact congrArg Sum.inr (leader_eq hw hg (leader_cross hw i)).symm

def keepPin (M : ℕ) (w : Rows n p) (j : Coordinate n p) :=
  (probeWeight M (w j.1 j.2)).1 && decide (rowKey M w j.1 = j.1)

/-- One flag read and a reserved read/write pair for each coordinate
ID. The layout, carry bits and representative flags are inputs. -/
def scanKeys (a M : ℕ) (w : Rows n p) : List (Coordinate n p) → List (Coordinate n p) × ℕ
  | [] => ([],0)
  | j::js =>
    let t := scanKeys a M w js
    (if keepPin M w j then j::t.1 else t.1,t.2+(2*a+1))

theorem scanKeys_spec (a M : ℕ) (w : Rows n p) (js : List (Coordinate n p)) :
    scanKeys a M w js = (js.filter (keepPin M w),js.length*(2*a+1)) := by
  induction js with
  | nil => simp [scanKeys]
  | cons j js ih =>
    simp only [scanKeys,ih,List.filter_cons,List.length_cons,Nat.succ_mul]

def keyPass (M : ℕ) (w : Rows n p) :=
  scanKeys (cursorWidth ((2+p)*n)) M w univ.toList

def keyFee (n p : ℕ) := (2+p)*n*(2*cursorWidth ((2+p)*n)+1)

def profileKeys (M : ℕ) (w : Rows n p) := (keyPass M w).1.toFinset

theorem keyPass_spec (M : ℕ) (w : Rows n p) :
    (keyPass M w).1.Nodup ∧ (profileKeys M w).card = (keyPass M w).1.length ∧
      (keyPass M w).2 = keyFee n p := by
  have hd : (keyPass M w).1.Nodup := by
    rw [keyPass,scanKeys_spec]
    exact (nodup_toList _).filter _
  refine ⟨hd,List.toFinset_card_of_nodup hd,?_⟩
  simp only [keyPass,scanKeys_spec,keyFee,length_toList,card_univ,Coordinate,Role,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]

theorem keys_iff {w : Rows n p} (hw : ∀ j, small M (w j)) (j : Coordinate n p) :
    j ∈ profileKeys M w ↔ w j.1 j.2 ≠ 0 ∧ rowKey M w j.1 = j.1 := by
  simp only [profileKeys,keyPass,scanKeys_spec,List.mem_toFinset,List.mem_filter,mem_toList,
    mem_univ,true_and,keepPin,Bool.and_eq_true,probeWeight_eq (hw j.1 j.2),decide_eq_true_eq]

theorem keys_positive {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : (profileGuard M w).1 = true) : 0 < (profileKeys M w).card := by
  obtain ⟨x,hx⟩ := ((profileGuard_iff hw).mp hg).2 (.inl false)
  exact card_pos.mpr ⟨(.inl false,x),(keys_iff hw _).mpr ⟨hx,rfl⟩⟩

theorem keys_subset {w : Rows n p} (hw : ∀ j, small M (w j)) :
    profileKeys M w ⊆ activePins M w :=
  fun j h => (activePins_iff hw j).mpr ((keys_iff hw j).mp h).1

/-- The strict saving needs two distinct matching roles, even if
their entire signed output rows happen to vanish. -/
theorem keys_lt {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : (profileGuard M w).1 = true) {i j : Fin p} (hne : i ≠ j)
    (h : Cross (middleRow w i) (middleRow w j)) : (profileKeys M w).card < supportSize w := by
  rw [← activePins_card hw]
  apply card_lt_card
  refine ⟨keys_subset hw,fun sub => ?_⟩
  have fixed (t : Fin p) : leader M w t = t := by
    obtain ⟨x,hx⟩ := ((profileGuard_iff hw).mp hg).2 (.inr t)
    have hm := sub ((activePins_iff hw (.inr t,x)).mpr hx)
    have eq : (Sum.inr (leader M w t) : Role p) = Sum.inr t := ((keys_iff hw _).mp hm).2
    exact Sum.inr.inj eq
  exact hne ((fixed i).symm.trans ((leader_eq hw hg h).trans (fixed j)))

def expandKeys (M : ℕ) (w : Rows n p) (z : ↥(profileKeys M w) → ℤ) (j : Coordinate n p) :=
  restorePins (profileKeys M w) z (rowKey M w j.1,j.2)

theorem expandKeys_eq (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hg : (profileGuard M w).1 = true) :
    expandKeys M w (pinValues N w (profileKeys M w)) = fun j => Pinned.entry N w j.1 j.2 := by
  funext j
  rw [rowKey_entry N hw j.1 j.2]
  unfold expandKeys restorePins
  split
  · rfl
  · rename_i h
    have hz : w (rowKey M w j.1) j.2 = 0 := by
      by_contra he
      exact h ((keys_iff hw _).mpr ⟨he,rowKey_fixed hw hg j.1⟩)
    exact (Pinned.entry_zero N w _ _ hz).symm

end DyadicRank.Cache.Slots.Deferred.Direct
