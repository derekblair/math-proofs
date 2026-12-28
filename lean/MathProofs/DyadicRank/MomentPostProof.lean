import MathProofs.DyadicRank.MomentPostVisit

/-! Correctness, exact movement charge and the untouched suffix
all refer to the same traversal of the supplied dirty tape. -/
noncomputable section
namespace DyadicRank.MomentPost
open MomentWire (Cells)
open MomentReuse (Keeps)
open MomentChoice (table)
open MomentKey (Plan)
variable {n : ℕ}

theorem visit_spec (k t : ℕ) (P : Plan n) (s : Cells) {m : ℕ}
    (h : Fits (span k t) P m) (hm : m ≤ s.length) :
    let z := visit k t P s
    z.row = table k t P ∧ Keeps m s z.tape ∧ z.moves = forks P * (8*span k t) := by
  induction P generalizing m s with
  | tip S =>
    simp only [visit,table,forks,Nat.zero_mul]
    exact ⟨rfl,Keeps.refl _ _,rfl⟩
  | fork D S l r ihl ihr =>
    rw [Fits] at h
    obtain ⟨hl,hb,hr⟩ := h
    let x := visit k t l s
    let y := visit k t r (x.tape.drop (span k t))
    obtain ⟨ex,kx,cx⟩ := ihl s hl hm
    have hx : m ≤ x.tape.length := hm.trans_eq kx.size.symm
    have ht : m-span k t ≤ (x.tape.drop (span k t)).length := by
      rw [List.length_drop]
      exact Nat.sub_le_sub_right hx _
    obtain ⟨ey,ky,cy⟩ := ihr _ hr ht
    have hk : Keeps m x.tape (encode k t x.row ++ y.tape) := by
      have he := encode_size k t x.row
      have hd : Keeps (m-span k t) (x.tape.drop (encode k t x.row).length) y.tape := by
        rw [he]
        exact ky
      have hu := restore (he.le.trans (hb.trans hx)) hd
      rw [he,Nat.add_sub_of_le hb] at hu
      exact hu
    rw [visit,finish_eq k t S.card x _ (hb.trans hx)]
    refine ⟨?_,kx.step hk,?_⟩
    · change combine k t S.card (encode k t (visit k t l s).row)
        (visit k t r (x.tape.drop (span k t))).row = _
      rw [ex,ey,combine_eq]
    · change (visit k t l s).moves + (visit k t r (x.tape.drop (span k t))).moves +
        8*span k t = _
      rw [cx,cy,forks,Nat.succ_mul,Nat.add_mul]

end DyadicRank.MomentPost
