import MathProofs.DyadicRank.MomentResidentVisit

/-! The first block is always the current row, including at tips.
Charge three moves per cell at a tip and eleven at a fork. -/
noncomputable section
namespace DyadicRank.MomentResident
open MomentChoice (table)
open MomentWire (Cells)
open MomentReuse (Keeps)
open MomentPost (forks restore)
open MomentKey (Plan)
variable {n k : ℕ}

theorem visit_spec (t : ℕ) (P : Plan n) (hk : 1 ≤ k) (s : Cells) {m : ℕ}
    (h : Fits (span k t) P m) (hm : m ≤ s.length) :
    let z := visit k t P s
    (∃ u, z.1 = encode k t (table k t P) ++ u) ∧ Keeps m s z.1 ∧
      z.2 = 3*span k t + forks P * (14*span k t) := by
  induction P generalizing m s with
  | tip S =>
    obtain ⟨he,ht,hc⟩ := put k t (table k t (.tip S)) s h hm
    exact ⟨⟨_,he⟩,ht,hc.trans (by rw [forks,Nat.zero_mul,Nat.add_zero])⟩
  | fork D S l r ihl ihr =>
    rw [Fits] at h
    obtain ⟨hl,hb,hr⟩ := h
    let x := visit k t l s
    let y := visit k t r (x.1.drop (span k t))
    let a := encode k t (table k t l)
    have he : a.length = span k t := encode_size _ _ _
    obtain ⟨⟨u,ex⟩,kx,cx⟩ := ihl s hl hm
    have hx : m ≤ x.1.length := hm.trans_eq kx.size.symm
    have ht : m-span k t ≤ (x.1.drop (span k t)).length := by
      rw [List.length_drop]
      exact Nat.sub_le_sub_right hx _
    obtain ⟨⟨v,ey⟩,ky,cy⟩ := ihr (x.1.drop (span k t)) hr ht
    have hkx : Keeps m x.1 (a ++ y.1) := by
      have hd : Keeps (m-span k t) (x.1.drop a.length) y.1 := by rw [he]; exact ky
      have hu := restore (he.le.trans (hb.trans hx)) hd
      rw [he,Nat.add_sub_of_le hb] at hu
      exact hu
    have ha : x.1.take (span k t) = a := by
      change x.1 = a ++ u at ex
      rw [ex,← he]
      simp
    have hv : m ≤ (a ++ y.1).length := hx.trans_eq hkx.size.symm
    obtain ⟨hz,kz,cz⟩ := merge_spec t D S l r hk (a ++ y.1) hb hv v (congrArg (a ++ ·) ey)
    change (∃ w, (merge k t S.card (x.1.take (span k t) ++ y.1)).1 =
        encode k t (table k t (.fork D S l r)) ++ w) ∧
      Keeps m s (merge k t S.card (x.1.take (span k t) ++ y.1)).1 ∧
      x.2+y.2+2*span k t+(merge k t S.card (x.1.take (span k t) ++ y.1)).2 = _
    rw [ha]
    refine ⟨⟨_,hz⟩,kx.step (hkx.step kz),?_⟩
    change x.2 = _ at cx
    change y.2 = _ at cy
    rw [cx,cy,cz,forks]
    ring

end DyadicRank.MomentResident
