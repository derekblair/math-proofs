import MathProofs.DyadicRank.StoredEdgeInsert

/-! Both fields are acquired before either write. At each iteration
the two cursors bound the unread pairs and the space still available
for cells respectively. The only test is on the remaining count. -/
noncomputable section
namespace DyadicRank.StoredEdge
open StoredLinked (firstCell)
open StoredTrie (stride fee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A n w : ℕ} {m : Bank} {f : Lists n} {as : List (Item n)}

structure State where
  mem : Bank
  cost : ℕ

def stepFee (A w : ℕ) := fee A w + fee A w + insertFee A w + (A+1)

def scan (A w : ℕ) : ℕ → ℕ → ℕ → State → State
  | 0, _, _, s => ⟨s.mem,s.cost+1⟩
  | k+1, i, p, s =>
    let y := pull A w s.mem i
    let x := pull A w s.mem y.2.1
    let z := insert A w x.1 y.1 p s.mem
    scan A w k x.2.1 z.2.1 ⟨z.1,s.cost+(y.2.2+x.2.2+z.2.2+(A+1))⟩

set_option maxHeartbeats 1200000 in
theorem scan_spec (hn : n < 2^w) (hw : w ≤ A) (hs : Tape A w m as)
    (h : Slots A (atCell A n as.length) m f)
    (hm : atCell A n as.length ≤ m.size) (ha : atCell A n as.length < 2^A) (v : ℕ) :
    let z := scan A w as.length (atPair A n w as.length) (atCell A n as.length) ⟨m,v⟩
    Slots A (firstCell A n) z.mem (as.foldl prepend f) ∧
      Window 0 (atCell A n as.length) m z.mem ∧
      z.cost = v+as.length*stepFee A w+1 := by
  induction as generalizing m f v with
  | nil =>
    simp only [List.length_nil,atCell,Nat.zero_mul,Nat.add_zero] at h ⊢
    exact ⟨h,Window.refl _ _ _,by simp [scan]⟩
  | cons a as ih =>
    have hi := (before_cell hw n (a::as).length).trans_lt ha
    rw [List.length_cons,pair_succ] at hi
    rw [List.length_cons,cell_succ] at h hm ha
    rw [Tape] at hs
    have hb : firstCell A n ≤ atCell A n as.length := Nat.le_add_right _ _
    have hl : (n+1)*A ≤ firstCell A n := Nat.le_add_left _ _
    obtain ⟨hd,he,hc,hz,hu⟩ := insert_spec a h hn hw hb hm ha
    have ht := (hs.2.2.keep hz (Or.inr (before_cell hw n as.length))).keep hu (Or.inl hl)
    have hx := (hz.widen (Nat.zero_le _) le_rfl).trans
      (hu.widen le_rfl ((hl.trans hb).trans (Nat.le_add_right _ _)))
    have hr := Nat.le_add_right (atCell A n as.length) (stride A)
    obtain ⟨hf,hg,hp⟩ := ih ht hd ((hr.trans hm).trans_eq hx.size.symm)
      (hr.trans_lt ha) (v+stepFee A w)
    have hy : atPair A n w as.length+w < 2^A := by omega
    simp only [List.length_cons,pair_succ,cell_succ,scan,pull_eq hi,pull_eq hy,
      hs.1,hs.2.1,he,hc,List.foldl_cons]
    refine ⟨hf,hx.trans (hg.widen le_rfl hr),?_⟩
    change (scan _ _ _ _ _ ⟨_,v+stepFee A w⟩).cost = _
    rw [hp,Nat.succ_mul]
    omega

end DyadicRank.StoredEdge
