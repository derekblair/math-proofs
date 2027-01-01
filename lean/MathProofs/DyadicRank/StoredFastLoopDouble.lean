import MathProofs.DyadicRank.StoredFastLoopAllowance

/-! Apply the same selection loop to the padded host. The argument
starts from the original lists, order and anchor. Both cross cuts
and the entire copy subtree are included in the resulting peak. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open StoredPad (hostList old extra)
variable {n r : ℕ} (o : Order (Fin n)) (G : Route.Input n) (a : Fin n)

def doubled := ordered (StoredPad.order o) (hostList G a)

theorem doubled_volume : volume (doubled o G a) (List.range (n+n)) ≤ Arena.entries G + 2*n := by
  apply (volume_le (StoredPad.order o) (hostList G a)).trans
  have he : (∑ x, (hostList G a (extra x)).length) = n := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [StoredPad.extra_row]
    · intro x _ hx
      simp [StoredPad.extra_row,hx]
  rw [Arena.entries, StoredPad.sum_sides,he]
  simp only [StoredPad.old_row,List.length_cons,List.length_map, Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one,Arena.entries]
  omega

theorem doubled_rank (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    Siblings (n+n) (doubled o G a) r :=
  ordered_bound _ _ (StoredPad.rank_bound o a hr hb)

def enlarged (M p : ℕ) : Shape := ⟨n+n,Arena.entries G + 2*n,M,p⟩

theorem doubled_grid (M p q : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    let s := enlarged G M p
    let N := doubled o G a
    let g := generate (n+n) N (pick q)
    peak (n+n) N s.screened ≤ r ∧ s.boundedGroups r (groups g) ∧
      fee s g ≤ 172 * (r*(Arena.entries G + 2*n) + (n+n+1)*r^2) * s.logSize^3 := by
  have hn := ordered_simple (StoredPad.order o) (hostList G a)
  have hd := doubled_rank o G a hr hb
  exact ⟨screened_peak (enlarged G M p) _ hr hn hd,
    grid (enlarged G M p) _ q hr hn hd (doubled_volume o G a)⟩

end DyadicRank.StoredBit.FastLoop.Pivot
