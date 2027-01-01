import MathProofs.DyadicRank.StoredProjectCost
import MathProofs.DyadicRank.StoredFastLoopRank

/-! Sum the factor calls over actual sibling splits in both directions.
Each term includes file formation from the supplied row streams, the
last scan, and all coefficient rows. The source merge is separate. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Batch (bits bits_mono)

def bill (q w h : ℕ) (N : Rows) (xs ys : List ℕ) :=
  let t := span ys
  let zs := (merge N (pick q) t h xs).chosen
  budget xs.length (keys N t xs).length (volume N xs) (volume N zs) (frame N t xs zs 0 w)

def treeBill (q w h : ℕ) (N : Rows) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | d+1, xs =>
    if xs.length < 2 then 0 else
      let u := left xs
      let v := right xs
      (bill q w h N u v + bill q w h N v u) +
        (treeBill q w h N d u + treeBill q w h N d v)

variable {r q h d L : ℕ} {N : Rows} {xs ys : List ℕ}

theorem bill_le (hr : 1 ≤ r) (hx : 1 ≤ xs.length) (hh : xs.length ≤ 2^h)
    (hp : (merge N (pick q) (span ys) h xs).peak ≤ r)
    (hl : bits (volume N xs) ≤ L) (w : ℕ) :
    bill q w h N xs ys ≤ allowance w r L xs.length (volume N xs) := by
  let zs := (merge N (pick q) (span ys) h xs).chosen
  have hg := merge_good (pick_selects q) hr hx hh hp
  have hit_le (us : List ℕ) : (keys N (span ys) us).length ≤ volume N us :=
    (inspect_size N (span ys) us.length us 0).2.trans_eq (inspect_size ..).1
  exact budget_le (l := frame N (span ys) xs zs 0 w) hr hg.width hg.pool.1 hx
    hg.pool.2 (hit_le xs) (hit_le zs) hl

theorem partition (N : Rows) (xs : List ℕ) (w r L : ℕ) :
    allowance w r L (left xs).length (volume N (left xs)) +
      allowance w r L (right xs).length (volume N (right xs)) =
      allowance w r L xs.length (volume N xs) := by
  have hv := volume_append N (left xs) (right xs)
  have hx : (left xs ++ right xs).length = (left xs).length + (right xs).length := List.length_append
  rw [halves] at hv hx
  rw [hv,hx]
  unfold allowance
  ring

theorem treeBill_le (hr : 1 ≤ r) (hd : d ≤ h) (hx : xs.length ≤ 2^d)
    (hp : (tree N (pick q) h d xs).peak ≤ r)
    (hl : bits (volume N xs) ≤ L) (w : ℕ) :
    treeBill q w h N d xs ≤ d * allowance w r L xs.length (volume N xs) := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [tree] at hp
    rw [treeBill]
    split
    · exact Nat.zero_le _
    · rename_i hs
      rw [ite_eq_right hs] at hp
      simp only [splitGrid,max_le_iff] at hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := half_size (by omega : 2 ≤ xs.length) hx
      have hv := volume_append N (left xs) (right xs)
      rw [halves] at hv
      have ha := (bits_mono (show volume N (left xs) ≤ volume N xs by omega)).trans hl
      have hb := (bits_mono (show volume N (right xs) ≤ volume N xs by omega)).trans hl
      have hd' : d ≤ h := by omega
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
      refine (Nat.add_le_add (Nat.add_le_add (bill_le hr h₁ (h₂.trans hw) hp.1.1 ha w)
        (bill_le hr h₃ (h₄.trans hw) hp.1.2 hb w))
        (Nat.add_le_add (ih hd' h₂ hp.2.1 ha) (ih hd' h₄ hp.2.2 hb))).trans_eq ?_
      rw [← Nat.mul_add,partition,Nat.succ_mul,Nat.add_comm]

theorem ranked (q : ℕ) [Fact q.Prime] {n : ℕ} (hr : 1 ≤ r)
    (hn : simple N (List.range n)) (hb : Siblings n N r) (w : ℕ) :
    let h := Nat.clog 2 n
    let v := volume N (List.range n)
    treeBill q w h N h (List.range n) ≤ h * allowance w r (bits v) n v := by
  intro h v
  have hx : (List.range n).length ≤ 2^h := by
    rw [List.length_range]
    exact Nat.le_pow_clog (by decide) n
  simpa only [List.length_range] using treeBill_le hr (le_refl h) hx
    (generated_le q hn hb) (le_refl (bits v)) w

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
