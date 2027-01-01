import MathProofs.DyadicRank.StoredBankMerge
import MathProofs.DyadicRank.StoredBankProject

/-! A shared pair of dirty banks suffices for all pivot tests and the
last transcript. The matrix of coefficient words reconstructs the cut
after taking residues, including when every candidate is discarded. -/
noncomputable section
namespace DyadicRank.StoredBank
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (mat order order_length plan project room total)
open StoredHit (Fits width width_spec)
variable {I : Type} [LinearOrder I] [Fintype I] {n U b q c k r : ℕ}
variable [Fact q.Prime] {m s : Bank} {R : I → Finset (Fin n)} {f : Feed I n}

structure Output (I : Type) where
  names : Finset I
  coeff : Matrix I names ℕ
  mem : Bank
  buf : Bank
  fee : ℕ

def build (b q c k r : ℕ) (f : Feed I n) (V : Matrix I (Fin n) ℕ) (m s : Bank) : Output I :=
  let A := width b c k (2*r)
  let u := merge A b q c k f (Nat.clog 2 (Fintype.card I)) (order I) m s
  let z := finish A b q c k f V u.names u.mem u.buf
  ⟨u.names,z.1,z.2.1,z.2.2.1,u.fee+z.2.2.2⟩

set_option maxHeartbeats 2200000 in
theorem build_spec (hq : q ≤ 2^b) (hf : Supplies q U R f)
    (hr : 1 ≤ r) (hk : (mat (ZMod q) R).rank ≤ r)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let z := build b q c k r f (mat ℕ R) m s
    z.names = (plan (ZMod q) R).ids ∧ z.names.card ≤ r ∧
      z.coeff = Bits.words (project (ZMod q) R z.names) ∧
      z.coeff.map (Nat.cast : ℕ → ZMod q) * Pivot.rows (mat (ZMod q) R) z.names = mat (ZMod q) R ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ total (ZMod q) R * (U+rate A b) := by
  let A := width b c k (2*r)
  let d := Nat.clog 2 (Fintype.card I)
  let u := merge A b q c k f d (order I) m s
  let t := (plan (ZMod q) R).ids
  obtain ⟨ha,hc,he⟩ := width_spec b c k (2*r)
  have h : Fits A b c k (2*r) m s := ⟨ha,hm,hc,he,hs⟩
  have hd : (order I).length ≤ 2^d := by rw [order_length]; exact Nat.le_pow_clog (by decide) _
  obtain ⟨hu,wu,vu,fu⟩ := merge_spec hq hf hr hk d _ hd h
  change u.names = t at hu
  obtain ⟨ht,hp⟩ := StoredPivot.factor (ZMod q) R
  have hl : u.names.card ≤ r := by rw [hu]; exact ht.trans hk
  obtain ⟨hz,wz,vz,fz⟩ := finish_spec hq hf u.names (by omega) (h.next wu vu)
  refine ⟨hu,hl,hz,?_,wu.trans wz,vu.trans vz,(Nat.add_le_add fu fz).trans_eq ?_⟩
  · have hx : (Bits.words (project (ZMod q) R u.names)).map (Nat.cast : ℕ → ZMod q) =
        project (ZMod q) R u.names := by
      ext i j
      exact ZMod.natCast_zmod_val _
    have hp' : (Bits.words (project (ZMod q) R u.names)).map (Nat.cast : ℕ → ZMod q) *
        Pivot.rows (mat (ZMod q) R) u.names = mat (ZMod q) R := by
      rw [hx,hu]
      exact hp
    exact (congrArg (fun W => W.map (Nat.cast : ℕ → ZMod q) *
      Pivot.rows (mat (ZMod q) R) u.names) hz).trans hp'
  · rw [← add_mul,hu,← add_assoc]
    rfl

theorem bound (hq : q ≤ 2^b) (hf : Supplies q U R f)
    (hr : 1 ≤ r) (hk : (mat (ZMod q) R).rank ≤ r)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    (build b q c k r f (mat ℕ R) m s).fee ≤
      ((Nat.clog 2 (Fintype.card I)+2)*room R r Finset.univ + Fintype.card I*(8*r^2)) *
        (U+rate (width b c k (2*r)) b) :=
  (build_spec hq hf hr hk hm hs).2.2.2.2.2.2.trans
    (Nat.mul_le_mul_right _ (StoredPivot.total_bound (ZMod q) R hr hk))

end DyadicRank.StoredBank
