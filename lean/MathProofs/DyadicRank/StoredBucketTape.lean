import MathProofs.DyadicRank.StoredBucketChain
import MathProofs.DyadicRank.StoredWalkTape

/-! Read both fields of every record. For an edge, read the old head
and write the target, predecessor and new head. A marker consumes its
fields but touches no occurrence word. Only the heads need clearing. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap
open Slab (Bank)
open StoredBit.Stream (get set set_spec)
open File (Heads Item select)
variable {n w e j : ℕ} {u b : Bank}

structure Port where
  heap : Bank
  used : ℕ
  reads : ℕ
  writes : ℕ
  probes : ℕ

def clear (w : ℕ) : ℕ → Bank → Port
  | 0, b => ⟨b,0,0,0,0⟩
  | k+1, b =>
    let a := clear w k (set w b k 0)
    { a with writes := a.writes + 1 }

theorem clear_spec (h : n*w ≤ b.size) :
    let s := clear w n b
    s.heap.size = b.size ∧ s.used = 0 ∧ s.reads = 0 ∧ s.writes = n ∧ s.probes = 0 ∧
      ∀ i, get w s.heap i = if i < n then 0 else get w b i := by
  induction n generalizing b with
  | zero => simp [clear]
  | succ k ih =>
    obtain ⟨hs,hv,ho⟩ := set_spec h (Nat.two_pow_pos w)
    obtain ⟨ha,hk,hr,hw,hp,he⟩ := ih
      (((Nat.mul_le_mul_right w (Nat.le_succ k)).trans h).trans_eq hs.symm)
    refine ⟨ha.trans hs,hk,hr,congrArg Nat.succ hw,hp,fun i => ?_⟩
    rw [clear]
    dsimp only
    rw [he]
    by_cases hi : i = k
    · subst i; simp [hv]
    · rw [ho i hi, show (i < k + 1) = (i < k) by apply propext; omega]

def scan (n w d : ℕ) (u : Bank) : ℕ → ℕ → Port → Port
  | 0, _, s => s
  | k+1, j, s =>
    let x := Slab.fetch d j u
    let y := Slab.fetch d (j+d) u
    let z := s.probes + x.2 + y.2
    let a : Port := if x.1.val < n then
               ⟨insert n w s.heap s.used x.1.val y.1.val,
                 s.used+1, s.reads+1, s.writes+3, z⟩
             else { s with probes := z }
    scan n w d u k (j+d+d) a

structure Ready (w e : ℕ) (s : Port) (v : Heads n) : Prop where
  rows : models w s.heap s.used v
  room : base n e * w ≤ s.heap.size
  reads : s.reads = s.used
  writes : s.writes = n + 3*s.used

theorem boot (h : base n e * w ≤ b.size) : Ready w e (clear w n b) (File.empty n) := by
  obtain ⟨hs,hk,hr,hw,_,he⟩ := clear_spec
    ((Nat.mul_le_mul_right w (show n ≤ base n e by unfold base; omega)).trans h)
  refine ⟨fun x => ?_, h.trans_eq hs.symm, hr.trans hk.symm, by rw [hw,hk]; omega⟩
  simp [File.empty, chain, he]

theorem scan_spec {d : ℕ} {s : Port} {v : Heads n}
    (xs : List (Item n)) (ht : File.tape u d j xs)
    (hc : s.used + xs.length = e + (select n xs).length)
    (hs : Ready w e s v) (hn : n ≤ 2^w) (he : e < 2^w) :
    let a := scan n w d u xs.length j s
    Ready w e a (File.collect u d xs.length j v).1 ∧ a.used = e ∧
      a.probes = s.probes + xs.length*(d+d) ∧ a.heap.size = s.heap.size := by
  induction xs generalizing j s v with
  | nil =>
    simp only [select, List.filter_nil, List.map_nil, List.length_nil, Nat.add_zero] at hc
    exact ⟨hs,hc,by simp [scan],rfl⟩
  | cons a xs ih =>
    rw [File.tape] at ht
    unfold Slab.load at ht
    simp only [List.length_cons, scan, File.collect, Slab.fetch_probes, ht.1, ht.2.1]
    by_cases hx : a.1.val < n
    · have hk : (select n (a :: xs)).length = (select n xs).length :=
        by simp [select, hx.ne]
      rw [hk, List.length_cons] at hc
      have hl : (select n xs).length ≤ xs.length := by
        rw [select, List.length_map]
        exact List.length_filter_le ..
      have hu : s.used+1 ≤ e := by omega
      obtain ⟨hb,hm⟩ := insert_spec hs.rows a hx hn (hu.trans_lt he)
        ((Nat.mul_le_mul_right w (show base n (s.used+1) ≤ base n e by unfold base; omega)).trans
          hs.room)
      let r : Port := ⟨insert n w s.heap s.used a.1.val a.2.val, s.used+1,
        s.reads+1, s.writes+3, s.probes+d+d⟩
      have hr : Ready w e r (File.put v a.1.val a.2.val) :=
        ⟨hm,hs.room.trans_eq hb.symm,congrArg Nat.succ hs.reads,
          by dsimp only [r]; rw [hs.writes]; omega⟩
      obtain ⟨ha,ha',hp,hb'⟩ := ih ht.2.2 (by dsimp only [r]; omega) hr
      simp only [if_pos hx]
      refine ⟨ha,ha',hp.trans ?_,hb'.trans hb⟩
      dsimp only [r]
      rw [Nat.succ_mul]
      omega
    · have hx' : a.1.val = n := by omega
      have hk : (select n (a :: xs)).length = (select n xs).length + 1 :=
        by simp [select,hx']
      rw [hk, List.length_cons] at hc
      let r := { s with probes := s.probes+d+d }
      have hr : Ready w e r v := ⟨hs.rows,hs.room,hs.reads,hs.writes⟩
      obtain ⟨ha,ha',hp,hb'⟩ := ih ht.2.2 (by dsimp only [r]; omega) hr
      have hf : File.put v a.1.val a.2.val = v := by simp [File.put, hx]
      rw [if_neg hx, hf]
      refine ⟨ha,ha',hp.trans ?_,hb'⟩
      dsimp only [r]
      rw [Nat.succ_mul]
      omega

end DyadicRank.StoredWalk.Bucket
