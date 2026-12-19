import MathProofs.PolyspacePoset.FrameEnds

/-! The size of a single expansion is independent of how many
subsets remain. In particular a scan suspends two successors. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b i s : ℕ} {p : Machine.Matrix n} {q l : DomainList p}

def outerSize (n : ℕ) :=
  digits n+3*candidateSize n+(digits n+(3*digits n+1+1+pairSize n+(3*digits n+1)+1)+1+1)+1
def innerSize (n : ℕ) := boardBits n+3*candidateSize n+(1+1+1)+1
def pickSize (n : ℕ) := boardBits n+3*choiceSize n+(1+1+1)+1
def stepSize (n : ℕ) :=
  emptySize n + (boardWriteSize n (litSize n)+1+1) + resumeSize n +
    outerSize n + innerSize n + 3 + finishSize n + pickSize n

theorem numbered_length (p : Machine.Matrix n) : (numbered p).length = n := by simp [numbered]

theorem small_open {c : ScanKind p} (db : n*n ≤ a) (g : c.good) (q : DomainList p)
    {z : Code} (h : Compact a s z) : Tight a (s+1+1) (openScan c q a z) := by
  have e : ((numbered p).filter (contains (labels p) q)).length ≤ n :=
    (List.length_filter_le ..).trans (numbered_length p).le
  exact (tight_block h).seq (tight_ask ⟨db,g,by simpa using e⟩ le_rfl)

theorem small_probe {c : ScanKind p} (db : n*n ≤ a) (g : c.good) (sl : l.length ≤ n) :
    Tight a (outerSize n+innerSize n) (c.probe l a) := by
  cases c with
  | outer j =>
    let b := a+digits n
    have e := (numbered_length p).le
    have t : SmallPiece b (fun i => .ask
        (.terminal (.left j (minus (labels p) (numbered p) l)) l i)) 1 :=
      fun _ hi => tight_ask ⟨by unfold b at hi; omega,⟨g,minus_size _ l e⟩,sl⟩ le_rfl
    have h := (small_embed (local_load (Nat.le_add_right a (digits n)) n)).pair t false n
    have k := ((h _ le_rfl).returning (Nat.le_add_right a _) (digits n)).offset
      (b := a) (k := digits n) le_rfl
    exact (k.switched (tight_block (compact_done a)) (candidate_bus (v := false) (d := n/2)
      (db.trans (Nat.le_add_right a (digits n))) e sl) (digits n) le_rfl).more (Nat.le_add_right ..)
  | inner v k q o =>
    have e : Tight a 1 (.ask (.pick (.fork v k q o l) o [] a)) :=
      tight_ask ⟨db,⟨g.1,g.2.1,g.2.2,sl⟩,by simpa using g.2.2⟩ le_rfl
    exact (e.switched (tight_block (compact_done a)) (candidate_bus (v := v) (d := q.length/2)
      (db.trans (Nat.le_add_right a (boardBits n))) g.2.1 sl) (boardBits n) le_rfl).more
        (Nat.le_add_left ..)

theorem filter_bus {c : Filter p} (db : n*n ≤ a) (g : c.good) (x : Point p) :
    Bus (a+c.offset) (choiceSize n) (c.wire x) := by
  have both (i : ℕ) (f : Point p → Formula) (r : DomainList p) (h : r.length ≤ n)
      (e : ∀ y, Bus (a+i) 2 (f y)) : Bus (a+i) (choiceSize n) (allBits f r) :=
    (all_bus r f (fun y _ => e y)).mono (Nat.add_le_add_right (Nat.mul_le_mul_right 4 h) _)
  cases c with
  | single v q o =>
    exact both _ _ q g.1 (fun y => (Bus.bit ((axis_lt v y x).trans_le (by omega))).neg)
  | fork v k q o l =>
    exact both _ _ _ (minus_size q l g.2.1)
      (fun y => (Bus.bit ((axis_lt v y x).trans_le (by omega))).neg)
  | last h l =>
    exact both _ _ l g.2 (fun y => (Bus.bit ((axis_lt h.rev x y).trans_le (by omega))).neg)

theorem small_step {r : Request p} (g : r.good) : Tight r.base (stepSize n) (expand r) := by
  cases r with
  | core v k q o a =>
    obtain ⟨db,hk,sq,so⟩ := g
    have empty := tight_block (p := p) (local_empty sq so a le_rfl)
    cases k with
    | zero => exact empty.more (by unfold stepSize; omega)
    | succ k =>
      rw [expand]
      split
      · exact empty.more (by unfold stepSize; omega)
      split
      · apply Tight.more (s := 1) _ (by unfold stepSize; omega)
        exact tight_ask ⟨db,⟨sq,so⟩,by simpa using so⟩ le_rfl
      · have init := local_board_write (a := a) (f := fun _ => constant n 0) sq so
          (fun _ _ => local_constant n 0)
        exact (small_open (c := .inner v k q o) db ⟨by omega,sq,so⟩ q (init a le_rfl)).more
          (by unfold stepSize; omega)
  | terminal h l a =>
    rw [expand]
    split
    · exact (small_resume g.1 g.2.1 none (Nat.zero_le _) a le_rfl).more (by unfold stepSize; omega)
    · apply Tight.more (s := 1) _ (by unfold stepSize; omega)
      exact tight_ask ⟨g.1,⟨g.2.1,g.2.2⟩,by simpa using g.2.2⟩ le_rfl
  | scan c xs l a =>
    obtain ⟨db,hc,len⟩ := g
    cases xs with
    | nil => exact (small_probe db hc len).more (by unfold stepSize; omega)
    | cons x xs =>
      rw [expand]
      rw [List.length_cons] at len
      apply Tight.more (s := 1+1+1) _ (by unfold stepSize; omega)
      refine Tight.seq (s := 1) (t := 1) ?_ ?_
      · exact tight_ask ⟨db,hc,by omega⟩ le_rfl
      · exact tight_ask ⟨db,hc,by rw [List.length_cons]; omega⟩ le_rfl
  | pick c xs l a =>
    obtain ⟨db,hc,len⟩ := g
    cases xs with
    | nil => exact (small_finish db hc len).more (by unfold stepSize; omega)
    | cons x xs =>
      rw [List.length_cons] at len
      have u : Tight a 1 (.ask (.pick c xs (l++[x]) a)) :=
        tight_ask ⟨db,hc,by simp; omega⟩ le_rfl
      have v : Tight a 1 (.ask (.pick c xs l a)) := tight_ask ⟨db,hc,by omega⟩ le_rfl
      have e : c.offset ≤ boardBits n := by cases c <;> simp [Filter.offset]
      exact (u.switched v (filter_bus db hc x) (boardBits n) (by omega)).more
        (by unfold stepSize pickSize; omega)

end PolyspacePoset.Store
