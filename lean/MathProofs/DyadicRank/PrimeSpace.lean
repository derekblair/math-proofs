import MathProofs.DyadicRank.DirectStream
import MathProofs.DyadicRank.PrimeRegisters

/-! The screened primes, CRT registers and projection workspace
at a boundary between calls of the signed solver. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
variable {n r : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}

/-- The prime width holds the round bound, including its last cursor. -/
theorem round_capacity (n M p : ℕ) :
    0 < WordSieve.rounds n M p ∧ WordSieve.rounds n M p + 1 ≤ 2^WordSieve.bits n M p := by
  let m := WordSieve.rounds n M p
  let x := m+height n*Sparse.perRow (Fin n)*n
  have hm : 0 < m := by
    dsimp only [m,WordSieve.rounds,Hier.primeCountBound]
    omega
  have hn : m+1 ≤ searchLimit x := by
    have hx : m ≤ x := Nat.le_add_right _ _
    exact (show m+1 ≤ 8*(x+1) by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.clog 2 (x+1))))
  exact ⟨hm,hn.trans (Nat.le_pow_clog (by decide : 1 < 2) (searchLimit x))⟩

/-- Count the prime array, one address register and two long words
between calls. Neither the workspace nor arithmetic scratch is in
this subtotal. The second bound is the entire prime transport fee. -/
theorem controller_bound (n M p : ℕ) :
    let t := Radix.requests (WordSieve.bound n M p)
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    t*(b+1)+cursorWidth t+2*k ≤ 5*k ∧ Radix.PrimeTape.fee b t ≤ 15*k := by
  intro t b k
  let m := WordSieve.rounds n M p
  have ht : t ≤ m := WordSieve.rounds_le n M p
  obtain ⟨hm,hpow⟩ := round_capacity n M p
  have hc : cursorWidth t ≤ b := Nat.clog_le_of_le_pow ((Nat.succ_le_succ ht).trans hpow)
  have hb : 0 < b := by
    have hu : m+1 ≤ 2^b := hpow
    by_contra! h
    rw [show b = 0 by omega,pow_zero] at hu
    omega
  have htb : t*b ≤ b*m := (Nat.mul_comm t b).le.trans (Nat.mul_le_mul_left b ht)
  have htl : t*cursorWidth t ≤ b*m := (Nat.mul_le_mul_left t hc).trans htb
  have htm : t ≤ b*m := ht.trans (Nat.le_mul_of_pos_left _ hb)
  have hl : cursorWidth t ≤ b*m := hc.trans (Nat.le_mul_of_pos_right _ hm)
  have hk : k = b*m+1 := rfl
  rw [Radix.PrimeTape.fee_eq,Nat.mul_succ t b]
  constructor <;> omega

set_option maxHeartbeats 1000000 in
theorem prime_space (σ : PrimeTable.Screening) (e : Ready o N v)
    (α M p : ℕ) (hr : bounded (host N) r (depth o) o.vertices)
    (query : StoreQuery o) (z : ℤ)
    (hu : ∀ q (h : Nat.Prime q), q ≤ 2^WordSieve.bits n M p →
      ∀ t : Store (Fin n) (ZMod q) (depth o), Fits r (depth o) t →
      Holds (edge (ZMod q) N) (depth o) o.vertices t →
      (query q h t).1 = (z : ZMod q).val) :
    let d := depth o
    let D := divisors d o.vertices (boards 0 o v)
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    let R := WordSieve.bound n M p
    let t := Radix.requests R
    let qs := (σ.run D t).1
    let h := Radix.certified σ D R (capture_bounds 0 e.tree).1
    let a := Radix.PrimeTape.pack b t qs h
    let addr := ramWidth n d α
    let s := reserveTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let w := (seedWorkspace (MomentGrid.bits (side n) b) s.2.1).1
    let f := oracle o (word n (Arena.entries N)) addr M p query v s.1.1 s.1.2.1
    a.data.size*(b+1) = t*(b+1) ∧ a.pos.val = t ∧
      (∀ i < t, i < a.data.size ∧ i < 2^cursorWidth t ∧
        (Radix.PrimeTape.fetch a.data i).val < 2^(b+1)) ∧
      ∀ i ≤ t,
        let y := (Radix.PrimeTape.atCut b k R t f w qs h i).1
        y.2.size = s.2.1.val ∧ y.2.size ≤ d*n*r+Shared.capacity n r ∧
        Radix.Valid b k R (fun q => (z : ZMod q)) (qs.drop i) y.1.1 ∧
        y.1.1.modulus < 2^(b*(t-i)+1) ∧ 2^(b*(t-i)+1) ≤ 2^k := by
  intro d D b k R t qs h a addr s w f
  have hd : 0 < D := (capture_bounds 0 e.tree).1
  have he : qs = moduli D R := (σ.spec D t).1
  obtain ⟨hl,hc,hp,hs⟩ := moduli_spec D R hd
  rw [← he] at hl hc hp hs
  have ht : qs.length = t := hl
  have hb (q : ℕ) (hq : q ∈ qs) : q ≤ 2^b := by
    have hm : q ∈ moduli D R := by rw [← he]; exact hq
    exact (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (screened_width 0 e M p q hm))
  obtain ⟨ha,hj,hcells⟩ := Radix.PrimeTape.pack_space b qs h ht hb
  refine ⟨ha,hj,hcells,?_⟩
  have hk : b*t+1 ≤ k := Nat.succ_le_succ (Nat.mul_le_mul_left b (WordSieve.rounds_le n M p))
  have hR : R < 2^k := by
    have hm := Radix.PrimeTape.product_bits qs hb
    rw [ht] at hm
    exact (show R < qs.prod by omega).trans (hm.trans_le (Nat.pow_le_pow_right (by decide) hk))
  let width := word n (Arena.entries N)
  let u := writeTape addr (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  let model := modelOracle o width addr M p query v u.1 u.2.1
  obtain ⟨ea,_,_,hlo,hhi⟩ := reserveTape_spec e hr α
  have hu' (q : ℕ) (hq : q ∈ qs) (hpr : q.Prime) : (model q hpr).1 = (z : ZMod q).val := by
    let : Fact q.Prime := ⟨hpr⟩
    obtain ⟨hh,hfit,_⟩ := modelOpen_spec e (hb q hq) width addr hr (hp q hq).2
    exact hu q hpr (hb q hq) _ hfit hh
  have hw : w.size = s.2.1.val := (seedWorkspace_spec (MomentGrid.bits (side n) b) s.2.1).1
  have hf : Radix.Refines (fun m : Shared.Ram.Mem => m.size = s.2.1.val) f model := by
    have eu : s.1 = u := ea
    dsimp only [f]
    rw [eu]
    exact oracle_refines e width addr M p query s.2.1.val hlo
  intro i hi
  obtain ⟨hw',hy⟩ := Radix.PrimeTape.registers hf (w := w) hw qs h ht hc hb hk hR z hu' i hi
  exact ⟨hw',hw'.trans_le hhi,hy⟩

end DyadicRank.Cache.Slots.Deferred.Direct
