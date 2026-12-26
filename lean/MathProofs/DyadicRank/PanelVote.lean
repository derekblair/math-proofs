import MathProofs.DyadicRank.CountPivots
import MathProofs.DyadicRank.WordBasis

/-! A maximum-cardinality ballot using the original indices of the reflexive inverse. -/
namespace DyadicRank.PanelVote
open Matrix SevenProduct SevenWords Pivot
variable {n b k p : ℕ}

def engine (n b p : ℕ) : Kernel :=
  if p = 2 then Original.binaryT n else Rank48.kernel b p (Rank48.generate b p)

theorem engine_ok [Fact p.Prime] (hp : p ≤ 2^b) : Correct (engine n b p) p := by
  unfold engine
  split
  next h => subst p; exact Quadrants.lift_correct _
  next h =>
    have hn : (16 : ZMod p) ≠ 0 := by
      have ht : (2 : ZMod p) ≠ 0 := by
        have hx : ((2 : ℕ) : ZMod p).val = 2 := by
          have := (Fact.out : p.Prime).two_le
          rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
        norm_num at hx
        intro he
        rw [he,ZMod.val_zero] at hx
        contradiction
      rw [show (16 : ZMod p) = 2^4 by norm_num]
      exact pow_ne_zero _ ht
    rw [Rank48.generate_eq hp hn]
    exact fun _ => Rank48.square_ok hp hn

def trial (b k p : ℕ) (A : Sq ℤ n) :=
  let M := Matrix.of fun i j => (Bits.reduce b p k (A i j)).1
  (Original.discover (engine n b p) b p M).rows

theorem trial_ok [Fact p.Prime] (hp : p ≤ 2^b) (A : Sq ℤ n)
    (ha : ∀ i j, (A i j).natAbs < 2^k) :
    let s := trial b k p A
    s.card = (over (ZMod p) A).rank ∧ s.card ≤ (Pivot.rows (over ℚ A) s).rank := by
  let M := over (ZMod p) A
  have e : (Matrix.of fun i j => (Bits.reduce b p k (A i j)).1) = words M := by
    ext i j
    rw [of_apply,Bits.reduce_spec _ hp _ _ (ha i j)]
    rfl
  rw [trial]
  dsimp only
  rw [e]
  let z := Original.discover (engine n b p) b p (words M)
  obtain ⟨hs,_,hm,_⟩ := Original.discover_ok (engine n b p) (engine_ok hp) hp M
  refine ⟨hs,?_⟩
  have hr := rank_submatrix_le (Pivot.rows M z.rows) id (fun j : z.cols => j.val)
  exact hs.le.trans (hm.ge.trans (hr.trans (reduction_le (Pivot.rows A z.rows) p)))

def width (n : ℕ) := Nat.clog 2 (n+1)

def pick (s t : Finset (Fin n)) :=
  if (TileController.below (width n) s.card t.card).1 then t else s

theorem pick_eq (s t : Finset (Fin n)) :
    pick s t = if s.card < t.card then t else s := by
  have h (u : Finset (Fin n)) : u.card < 2^width n := by
    have hu := Finset.card_le_univ u
    rw [Fintype.card_fin] at hu
    exact (Nat.lt_succ_of_le hu).trans_le (Nat.le_pow_clog (by decide) _)
  simp [pick,TileController.below_spec _ _ _ (h s) (h t)]

def winner (b k : ℕ) (A : Sq ℤ n) : List ℕ → Finset (Fin n)
  | [] => ∅
  | p::ps => pick (trial b k p A) (winner b k A ps)

theorem winner_ok (A : Sq ℤ n) (ha : ∀ i j, (A i j).natAbs < 2^k)
    (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ p ≤ 2^b) :
    let s := winner b k A ps
    s.card ≤ (Pivot.rows (over ℚ A) s).rank ∧
      ∀ q ∈ ps, (trial b k q A).card ≤ s.card := by
  induction ps with
  | nil => simp [winner]
  | cons p ps ih =>
    obtain ⟨hq,hb⟩ := hp p List.mem_cons_self
    let : Fact p.Prime := ⟨hq⟩
    obtain ⟨hr,ht⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
    have hs := (trial_ok hb A ha).2
    rw [winner,pick_eq]
    dsimp only
    constructor
    · by_cases h : (trial b k p A).card < (winner b k A ps).card
      · rw [ite_eq_left h]; exact hr
      · rw [ite_eq_right h]; exact hs
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · split <;> omega
      · have := ht q h
        split <;> omega

theorem rational (A : Sq ℤ n) (W : ℕ) (hw : 1 ≤ W) (ha : ∀ i j, |A i j| ≤ W)
    (hk : ∀ i j, (A i j).natAbs < 2^k) :
    let s := winner (Bits.wordWidth n W) k A (moduli 1 (Gram.cap n W))
    s.card = (over ℚ A).rank ∧ (Pivot.rows (over ℚ A) s).rank = (over ℚ A).rank := by
  have hd := detects A W hw ha
  rw [Fintype.card_fin] at hd
  obtain ⟨p,hm,hh,he⟩ := hd
  let := hh
  let ps := moduli 1 (Gram.cap n W)
  have hp (q) (h : q ∈ ps) : q.Prime ∧ q ≤ 2^Bits.wordWidth n W :=
    ⟨((moduli_spec 1 _ Nat.one_pos).2.2.1 q h).1,Bits.prime_fits n W n q le_rfl h⟩
  obtain ⟨hr,ht⟩ := winner_ok A hk ps hp
  have hl := ht p hm
  rw [(trial_ok (hp p hm).2 A hk).1,he] at hl
  have hu : (Pivot.rows (over ℚ A) (winner (Bits.wordWidth n W) k A ps)).rank ≤
      (over ℚ A).rank := rank_submatrix_le _ _ _
  exact ⟨le_antisymm (hr.trans hu) hl,le_antisymm hu (hl.trans hr)⟩


/-- One OR per entry, including the initial false accumulator. -/
def foldFlags (b : ℕ) (f : Fin n → ℕ) : List (Fin n) → Bool × ℕ
  | [] => (false,0)
  | j::js =>
    let z := Bits.zeroTest b (f j)
    let r := foldFlags b f js
    (!z.1 || r.1,z.2+1+r.2)

theorem foldFlags_ok (b : ℕ) (f : Fin n → ℕ) (l : List (Fin n)) :
    (foldFlags b f l).1 = true ↔ ∃ j ∈ l, (Bits.zeroTest b (f j)).1 = false := by
  induction l with
  | nil => simp [foldFlags]
  | cons j l ih => simp [foldFlags,ih]

theorem foldFlags_cost (f : Fin n → ℕ) (hf : ∀ j, f j < 2^b) (l : List (Fin n)) :
    (foldFlags b f l).2 = l.length*(b+1) := by
  induction l with
  | nil => simp [foldFlags]
  | cons j l ih =>
    simp only [foldFlags,Bits.zeroTest_spec b (hf j),ih,List.length_cons]
    ring

def flags (b : ℕ) (G : Sq ℕ n) :=
  let r := fun i => foldFlags b (fun j => G j i) (List.finRange n)
  (Finset.univ.filter fun i => (r i).1, ∑ i, (r i).2)

theorem flags_eq (b : ℕ) (G : Sq ℕ n) :
    (flags b G).1 = (Original.scan b G).rows := by
  ext i
  simp [flags,Original.scan,foldFlags_ok]

theorem flags_cost (G : Sq ℕ n) (h : ∀ i j, G i j < 2^b) :
    (flags b G).2 = n*(n*(b+1)) := by
  have e (i : Fin n) := foldFlags_cost (fun j => G j i) (fun j => h j i) (List.finRange n)
  simp [flags,e]

def count (s : Finset (Fin n)) := Original.tally (width n) s (List.finRange n)

theorem count_ok (s : Finset (Fin n)) : count s = (s.card,n*width n) := by
  rw [count,Original.tally_ok _ _ _ (by
    simpa [width] using Nat.le_pow_clog (by decide : 1 < 2) (n+1))]
  rw [List.length_finRange,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 2
  ext i
  simp

def compareRows (s t : Finset (Fin n)) :=
  let u := count s
  let v := count t
  let z := TileController.below (width n) u.1 v.1
  (if z.1 then t else s,u.2+v.2+z.2)

theorem compareRows_ok (s t : Finset (Fin n)) :
    compareRows s t = (pick s t,(2*n+1)*width n) := by
  have h (u : Finset (Fin n)) : u.card < 2^width n := by
    have hu := Finset.card_le_univ u
    rw [Fintype.card_fin] at hu
    exact (Nat.lt_succ_of_le hu).trans_le (Nat.le_pow_clog (by decide) _)
  simp only [compareRows,count_ok,pick,TileController.below_spec _ _ _ (h s) (h t)]
  congr 1
  ring
end DyadicRank.PanelVote
