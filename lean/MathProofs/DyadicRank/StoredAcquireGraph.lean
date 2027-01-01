import MathProofs.DyadicRank.StoredAcquireScan

/-! Only the specification uses a sequence of records. The order row
may be interleaved arbitrarily with the graph. After checking its
length, the ordinary permutation test still has to check uniqueness. -/
noncomputable section
namespace DyadicRank.StoredAcquire
open Batch (bits lt_two_pow)
open StoredEdge (Item values stable atCell setup setup_eq limits clear start_spec
  startFee setupFee image)
open StoredLinked (width widths footprint Image)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {B n e p M : ℕ} {u m : Bank} {o : Order (Fin n)} {N : Route.Input n}

structure Graph (p M : ℕ) (o : Order (Fin n)) (N : Route.Input n) (u : Bank) : Prop where
  length : u.size = size n p M (Arena.entries N)
  pairs : ∃ xs : List (Item n), xs.length = Arena.entries N+n ∧
    Tape (front n p M) (bits n) u xs.reverse ∧
    (∀ x : Fin n, values xs x.val = N x) ∧ values xs n = o.vertices

theorem exact_stop (N : Route.Input n) (p M : ℕ) :
    size n p M (Arena.entries N) = stop (front n p M) (bits n) (Arena.entries N+n) := by
  by_cases h : bits n = 0
  · have hn := lt_two_pow n
    rw [h,pow_zero] at hn
    have hz : n = 0 := by omega
    subst n
    simp [size,Arena.entries,stop]
  · rw [size,pitch,max_eq_right (by omega)]; rfl

def acquire (B n e : ℕ) (u m : Bank) :=
  let A := width n e
  let z := setup A n e (bits n)
  let d := clear A z.1 0 ⟨m,0⟩
  let t := scan A B n (bits n) u z.2.1 u.size z.2.2.2.1 0 d
  (t.1,t.2.mem,t.2.cost+z.2.2.2.2)

def price (B n e : ℕ) :=
  let A := width n e
  startFee A n + (e+n)*stepFee A B (bits n) + (A+A+3) + setupFee A

set_option maxHeartbeats 1600000 in
theorem acquire_spec (h : Graph p M o N u) (hu : u.size < 2^B)
    (hr : footprint (width n (Arena.entries N)) n (Arena.entries N) ≤ m.size) :
    let e := Arena.entries N
    let A := width n e
    let z := acquire B n e u m
    z.1 = true ∧ Window 0 (footprint A n e) m z.2.1 ∧
      Image A o N z.2.1 ∧ z.2.2 = price B n e := by
  intro e A
  obtain ⟨xs,hl,ht,hg,ho⟩ := h.pairs
  have hlen : xs.reverse.length = e+n := by rw [List.length_reverse]; exact hl
  have hi : u.size = stop (front n p M) (bits n) (e+n) :=
    h.length.trans (exact_stop _ _ _)
  have hb : (n+1)*A ≤ atCell A n (e+n) :=
    (Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)
  have ha : atCell A n (e+n) < 2^A := (widths n e).2
  have hw : bits n ≤ A := (limits n e).2.2.2
  have hd := hb.trans hr
  have hf := hb.trans_lt ha
  obtain ⟨hw',hz,hc⟩ := start_spec hd hf (atCell A n (e+n))
  have hm : atCell A n (e+n) ≤ (clear A (n+1) 0 ⟨m,0⟩).mem.size :=
    hr.trans_eq hw'.size.symm
  have hi' := hi.symm.trans_lt hu
  rw [← hlen] at hz hm ha hi'
  obtain ⟨hok,hs,he,hp⟩ := scan_spec (lt_two_pow n) hw ht hi'
    (f := fun _ => []) (by rw [stable,ho,List.append_nil,Arena.length_eq]) hz hm ha
    (clear A (n+1) 0 ⟨m,0⟩).cost
  rw [hlen,← hi] at hok hs he hp
  have hx := (hw'.widen le_rfl hb).trans he
  have hy := image xs hg ho (hd.trans_eq hx.size.symm) hf hs
  conv at hp => rhs; rw [hc]
  dsimp only [acquire]
  rw [setup_eq]
  exact ⟨hok,hx,hy,congrArg (· + setupFee A) hp⟩

end DyadicRank.StoredAcquire
