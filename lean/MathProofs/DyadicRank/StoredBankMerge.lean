import MathProofs.DyadicRank.StoredBankFeed

/-! Pass the same banks from child to child and into the parent.
Only the selected names survive a pool, even at a rank drop. -/
noncomputable section
namespace DyadicRank.StoredBank
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (tree tree_spec mat bill batch keep)
open StoredHit (Fits)
variable {I : Type} [LinearOrder I] {n A b q c k r D U : ℕ}
variable [Fact q.Prime] {m s : Bank} {R : I → Finset (Fin n)} {f : Feed I n}

def compress (A b q c k : ℕ) (f : Feed I n) (t : Finset I)
    (m s : Bank) : StoredHit.Result I :=
  let z := pool A b q c k f t m s
  ⟨(z.steps.map StoredPivot.Step.row).toFinset.image Subtype.val,z.mem,z.buf,z.fee⟩

theorem compress_spec (hq : q ≤ 2^b) (hf : Supplies q U R f)
    (t : Finset I) (ht : t.card ≤ D) (h : Fits A b c k D m s) :
    let z := compress A b q c k f t m s
    z.names = keep (ZMod q) R t ∧ Window c (c+D*(D*b)) m z.mem ∧
      Window k (k+D*A) s z.buf ∧ z.fee ≤ batch (ZMod q) R t * (U+rate A b) := by
  obtain ⟨he,hw,hv,hb⟩ := pool_spec hq hf t ht h
  refine ⟨?_,hw,hv,hb⟩
  simp only [compress,he,keep,StoredPivot.ids,List.map_map,Function.comp_def,StoredWord.record]
  ext x
  simp only [Finset.mem_image,List.mem_toFinset]

def merge (A b q c k : ℕ) (f : Feed I n) :
    ℕ → List I → Bank → Bank → StoredHit.Result I
  | 0, xs, m, s => compress A b q c k f xs.toFinset m s
  | d+1, xs, m, s =>
    let x := merge A b q c k f d (left xs) m s
    let y := merge A b q c k f d (right xs) x.mem x.buf
    let z := compress A b q c k f (x.names ∪ y.names) y.mem y.buf
    { z with fee := z.fee + (x.fee+y.fee) }

set_option maxHeartbeats 2000000 in
theorem merge_spec (hq : q ≤ 2^b) (hf : Supplies q U R f)
    (hr : 1 ≤ r) (hk : (mat (ZMod q) R).rank ≤ r)
    (d : ℕ) (xs : List I) (hd : xs.length ≤ 2^d)
    (h : Fits A b c k (2*r) m s) :
    let z := merge A b q c k f d xs m s
    z.names = (tree (ZMod q) R d xs).ids ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ bill (ZMod q) R (tree (ZMod q) R d xs) * (U+rate A b) := by
  induction d generalizing xs m s with
  | zero =>
    have ht : xs.toFinset.card ≤ 2*r :=
      xs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simpa only [merge,bill,tree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      using compress_spec hq hf _ ht h
  | succ d ih =>
    rw [pow_succ] at hd
    have hl : (left xs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hu : (right xs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    let x := merge A b q c k f d (left xs) m s
    let y := merge A b q c k f d (right xs) x.mem x.buf
    obtain ⟨ex,ux,vx,fx⟩ := ih _ hl h
    obtain ⟨ey,uy,vy,fy⟩ := ih _ hu (h.next ux vx)
    have ht : (x.names ∪ y.names).card ≤ 2*r := by
      rw [two_mul]
      apply (Finset.card_union_le _ _).trans
      exact Nat.add_le_add (ex ▸ ((tree_spec (ZMod q) R d (left xs)).2.1.trans hk))
        (ey ▸ ((tree_spec (ZMod q) R d (right xs)).2.1.trans hk))
    obtain ⟨ez,uz,vz,fz⟩ := compress_spec hq hf _ ht ((h.next ux vx).next uy vy)
    change x.names = _ at ex
    change y.names = _ at ey
    refine ⟨ez.trans ?_,ux.trans (uy.trans uz),vx.trans (vy.trans vz),
      (Nat.add_le_add fz (Nat.add_le_add fx fy)).trans_eq ?_⟩
    · rw [ex,ey,tree]
    · simp only [ex,ey,bill,tree,List.map_cons,List.map_append,List.sum_cons,
        List.sum_append,add_mul]

end DyadicRank.StoredBank
