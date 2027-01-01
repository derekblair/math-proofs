import MathProofs.DyadicRank.StoredAcquirePairs

/-! The external cursor and the allocation cursor can have different
widths. Never materialize a pair tape in the allocation bank. A failed
pair can leave a partial directory but cannot trigger a bad insertion. -/
noncomputable section
namespace DyadicRank.StoredAcquire
open StoredEdge (Item Lists State prepend Slots insert insert_spec insertFee
  pull pull_eq atCell cell_succ)
open StoredLinked (firstCell)
open StoredTrie (stride fee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A B n w v : ℕ} {m u : Bank} {f : Lists n} {as : List (Item n)}

def stepFee (A B w : ℕ) := fee B w + fee B w + testFee A w + insertFee A w + (A+1)

def scan (A B n w : ℕ) (u : Bank) : ℕ → ℕ → ℕ → ℕ → State → Bool × State
  | 0, _, _, c, s =>
    let z := finish A n c
    (z.1,⟨s.mem,s.cost+z.2⟩)
  | k+1, i, p, c, s =>
    let y := pull B w u i
    let x := pull B w u y.2.1
    let t := gate A w n x.1 y.1 c
    if t.1 then
      let z := insert A w x.1 y.1 p s.mem
      scan A B n w u k x.2.1 z.2.1 t.2.1
        ⟨z.1,s.cost+(y.2.2+x.2.2+t.2.2+z.2.2+(A+1))⟩
    else (false,⟨s.mem,s.cost+(y.2.2+x.2.2+t.2.2+1)⟩)

set_option maxHeartbeats 1600000 in
theorem scan_spec (hn : n < 2^w) (hw : w ≤ A) (hs : Tape v w u as)
    (hi : stop v w as.length < 2^B)
    (hl : (as.foldl prepend f n).length = n)
    (h : Slots A (atCell A n as.length) m f)
    (hm : atCell A n as.length ≤ m.size) (ha : atCell A n as.length < 2^A) (b : ℕ) :
    let z := scan A B n w u as.length (stop v w as.length) (atCell A n as.length)
      (f n).length ⟨m,b⟩
    z.1 = true ∧ Slots A (firstCell A n) z.2.mem (as.foldl prepend f) ∧
      Window 0 (atCell A n as.length) m z.2.mem ∧
      z.2.cost = b+as.length*stepFee A B w+(A+A+3) := by
  have hN := hn.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  induction as generalizing m f b with
  | nil =>
    simp only [List.foldl_nil] at hl
    simp only [List.length_nil,atCell,Nat.zero_mul,Nat.add_zero] at h ⊢
    simp only [scan,hl,finish_spec hN hN,decide_true,List.foldl_nil]
    exact ⟨trivial,h,Window.refl _ _ _,trivial⟩
  | cons a as ih =>
    have ht := gate_ok a hn hN ((grows (a::as) f).trans_eq hl)
    rw [List.length_cons,stop_succ] at hi
    rw [List.length_cons,cell_succ] at h hm ha
    rw [Tape] at hs
    have hb : firstCell A n ≤ atCell A n as.length := Nat.le_add_right _ _
    have hd : (n+1)*A ≤ firstCell A n := Nat.le_add_left _ _
    obtain ⟨hz,he,hc,hx,hu⟩ := insert_spec a h hn hw hb hm ha
    have hy := (hx.widen (Nat.zero_le _) le_rfl).trans
      (hu.widen le_rfl ((hd.trans hb).trans (Nat.le_add_right _ _)))
    have hr := Nat.le_add_right (atCell A n as.length) (stride A)
    obtain ⟨ho,hf,hg,hp⟩ := ih hs.2.2.2 (by omega) hl hz
      ((hr.trans hm).trans_eq hy.size.symm) (hr.trans_lt ha) (b+stepFee A B w)
    have hi' : stop v w as.length+w < 2^B := by omega
    simp only [List.length_cons,stop_succ,cell_succ,scan,pull_eq hi,pull_eq hi',
      hs.1,hs.2.1,ht hs.2.2.1,ite_true,he,hc,List.foldl_cons]
    refine ⟨ho,hf,hy.trans (hg.widen le_rfl hr),?_⟩
    exact hp.trans (by rw [Nat.succ_mul]; omega)

end DyadicRank.StoredAcquire
