import MathProofs.DyadicRank.PanelLedger
import MathProofs.DyadicRank.SlotArchive

/-! Transport a positional ballot to a batch of original archive keys. -/
noncomputable section
namespace DyadicRank.Cache
open Matrix Finset Sparse PrimeTable Arena
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J] {d : ℕ}

def transport {s : Finset I} (e : Fin d ≃ ↥s) (t : Finset (Fin d)) :=
  t.image fun i => (e i).val

theorem transport_basis (R : I → Finset J) {s : Finset I} (e : Fin d ≃ ↥s)
    (t : Finset (Fin d))
    (hc : t.card = (Pivot.over ℚ ((gram R s).submatrix e e)).rank)
    (hr : (Pivot.rows (Pivot.over ℚ ((gram R s).submatrix e e)) t).rank =
      (Pivot.over ℚ ((gram R s).submatrix e e)).rank) :
    BasisFor R s (transport e t) := by
  let U := Pivot.rows (Sparse.data R) s
  let u := transport e t
  have hs : u ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (e j).property
  have hcard : u.card = t.card :=
    card_image_of_injective _ (Subtype.val_injective.comp e.injective)
  have hg : Pivot.over ℚ ((gram R s).submatrix e e) = (U * Uᵀ).submatrix e e :=
    congrArg (fun M => Matrix.submatrix M e e) (gram_rat R s)
  rw [hg,rank_submatrix,rank_self_mul_transpose] at hc hr
  refine ⟨hs,hcard.trans hc,?_⟩
  let f : t → u := fun i => ⟨(e i.val).val,mem_image_of_mem _ i.property⟩
  have hx : Pivot.rows ((U * Uᵀ).submatrix e e) t =
      (Pivot.rows (Sparse.data R) u).submatrix f id * Uᵀ.submatrix id e := by
    ext i j
    simp only [Pivot.rows,submatrix_apply,Matrix.mul_apply]
    rfl
  rw [hx] at hr
  have hb : U.rank ≤ (Pivot.rows (Sparse.data R) u).rank :=
    hr.ge.trans ((rank_mul_le_left _ _).trans (rank_submatrix_le _ _ _))
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row] at hb
  exact Submodule.eq_of_le_of_finrank_le (Sparse.monotone _ hs) hb

def slotVote (ps : List ℕ) (W : ℕ) (v : Array I) (hv : v.toList.Nodup)
    (M : Matrix (keys v) (keys v) ℤ) : Selected I :=
  let e := positions v hv
  let z := PanelVote.run (Bits.wordWidth v.size W) (bits W) (M.submatrix e e)
    (ps.take (request v.size W))
  let t := transport e z.1
  ⟨(v.toList.filter (· ∈ t)).toArray,by simpa using hv.filter (fun i => decide (i ∈ t)),
    0,0,z.2,v.size⟩

theorem slotVote_spec (R : I → Finset J) (v : Array I) (hv : v.toList.Nodup)
    (n : ℕ) (hn : v.size ≤ n) :
    let W := limit J
    let b := Bits.wordWidth v.size W
    let z := slotVote (bank n W).1 W v hv (gram R (keys v))
    BasisFor R (keys v) (keys z.ids) ∧
      z.algebra = rounds v.size W * (PanelVote.overhead v.size b (bits W) +
        (2*v.size+1)*PanelVote.width v.size) := by
  let W := limit J
  let e := positions v hv
  let A := (gram R (keys v)).submatrix e e
  let ps := moduli 1 (Gram.cap v.size W)
  have ha (i j) : |A i j| ≤ (W : ℤ) := gram_bound R _ (e i) (e j)
  have hk (i j) : (A i j).natAbs < 2^bits W := by
    have h := ha i j
    exact (Nat.lt_succ_of_le (show (A i j).natAbs ≤ W by omega)).trans_le
      (Nat.le_pow_clog (by decide) _)
  have hp (p) (h : p ∈ ps) : p.Prime ∧ p ≤ 2^Bits.wordWidth v.size W :=
    ⟨((moduli_spec 1 _ Nat.one_pos).2.2.1 p h).1,Bits.prime_fits _ _ _ _ le_rfl h⟩
  have he := PanelVote.run_ok A hk ps hp
  obtain ⟨hc,hr⟩ := PanelVote.rational A W (le_max_left _ _) ha hk
  have ht := transport_basis R e _ hc hr
  simp only [slotVote,bank_eq _ _ _ hn]
  unfold A e ps W at he
  rw [he]
  dsimp only
  rw [retain _ _ ht.subset]
  exact ⟨ht,rfl⟩

end DyadicRank.Cache
