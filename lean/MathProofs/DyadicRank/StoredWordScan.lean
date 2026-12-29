import MathProofs.DyadicRank.StoredWordRate

/-! Keep original pivot IDs, column positions and normalized words.
A miss leaves the whole transform in place. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
open StoredPivot (hits sample Step)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I] {q b : ℕ}

def scan (b q : ℕ) (R : I → Finset J) :
    List J → Matrix I I ℕ → List (Step I J ℕ) × ℕ
  | [], _ => ([],0)
  | j::js, P =>
    let v := gather b q P (hits R j)
    let a := Bits.pivotScan b (StoredPivot.order I) v.1
    match a.1 with
    | none =>
      let t := scan b q R js P
      (t.1,v.2+a.2+t.2)
    | some i =>
      let u := advance b q P v.1 i
      let t := scan b q R js u.1.2
      (⟨i,j,u.1.1⟩::t.1,v.2+a.2+u.2+t.2)

def tests (R : I → Finset J) (j : J) :=
  2*Fintype.card I + Fintype.card I*(hits R j).card

set_option maxHeartbeats 1000000 in
theorem scan_spec [Fact q.Prime] (hq : q ≤ 2^b) (R : I → Finset J) (js : List J)
    (P : Matrix I I (ZMod q)) :
    let d := Fintype.card I
    let w := StoredPivot.scan R js P
    (scan b q R js (Bits.words P)).1 = w.map record ∧
    (scan b q R js (Bits.words P)).2 ≤
      ((js.map (tests R)).sum + w.length*(d+2*d^2))*rate b := by
  induction js generalizing P with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j js ih =>
    have ht := Bits.pivotScan_cost_le b (StoredPivot.order I) (digits (sample R P j))
    rw [StoredPivot.order_length] at ht
    have ha := column_le b _ (hits R j).card _ ht
    dsimp only
    simp only [scan,gather_spec hq,find_eq hq,StoredPivot.scan,StoredPivot.order,
      List.map_cons,List.sum_cons]
    cases e : (univ.sort (· ≤ ·)).find? (fun i => decide (sample R P j i ≠ 0)) with
    | none =>
      obtain ⟨he,hc⟩ := ih P
      exact ⟨he,(Nat.add_le_add ha hc).trans_eq (by unfold tests; ring)⟩
    | some i =>
      have hi : sample R P j i ≠ 0 := by simpa using List.find?_some e
      have hd : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      obtain ⟨he,hc⟩ := ih (StoredPivot.update P (sample R P j)
        (fun k => P i k / sample R P j i))
      simp only [advance_spec hq P (sample R P j) i hi,List.map_cons,List.length_cons]
      exact ⟨congrArg (List.cons _) he,
        (Nat.add_le_add (Nat.add_le_add ha (success_le b _ hd)) hc).trans_eq
          (by unfold tests; ring)⟩

end DyadicRank.StoredWord
