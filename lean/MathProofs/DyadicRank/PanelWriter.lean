import MathProofs.DyadicRank.RowWriter

/-! Build both kinds of dictionary in the same arena. Every source
lookup recovers a row, including the empty row for an absent source. -/
namespace DyadicRank.Arena
open Heap Route Finset
variable {n : ℕ} {h g : Heap n} {p : ℕ} {b : Panel n}

structure Index (h : Heap n) (p : ℕ) (b : Panel n) : Prop where
  bound : p ≤ h.top
  spec : ∀ x, Resident h (get h p x) (row b x)

theorem empty_index (h : Heap n) : Index h 0 .nil := by
  refine ⟨Nat.zero_le _,fun x => ?_⟩
  simpa [row] using resident_empty h

theorem Index.persist (a : Good h) (e : Extends h g) (i : Index h p b) : Index g p b := by
  refine ⟨i.bound.trans e.le,fun x => ?_⟩
  rw [get_same a e i.bound]
  exact (i.spec x).persist a e

theorem Index.add (a : Good h) (i : Index h p b) (x : Fin n) {c : Cell} {r : Row n}
    (t : Resident h c r) :
    let u := set h p x c
    Index u u.top (write b x r).1 := by
  have f := (set_effect a p x t.fits).toExtends
  refine ⟨le_rfl,fun y => ?_⟩
  simp only [get_set a i.bound x y t.fits,row,fetch_write]
  by_cases hy : y = x
  · simp only [hy,ite_true,Option.getD_some]
    exact t.persist a f
  · simp only [hy,ite_false]
    exact (i.spec y).persist a f

def buildRows (N : Input n) (maskRoot : ℕ) : List (Fin n) → Heap n → Heap n × ℕ
  | [], h => (h,0)
  | x::xs, h =>
    let u := buildRows N maskRoot xs h
    let v := writeRow (some maskRoot) (N x) u.1
    let g := set v.1 u.2 x v.2
    (g,g.top)

def buildFee (N : Input n) (xs : List (Fin n)) :=
  volume N xs * rowFee n + xs.length * (2*height n+1)

theorem build_spec (N : Input n) (xs : List (Fin n)) (hx : xs.Nodup) (a : Good h)
    {c : Cell} {r : Row n} (m : Resident h c r) :
    let u := buildRows N c.2 xs h
    Effect h u.1 (buildFee N xs) ∧ Index u.1 u.2 (fill N r xs).1 := by
  induction xs with
  | nil =>
    simp only [buildRows,fill,buildFee,volume,List.toFinset_nil, sum_empty,List.length_nil,
      zero_mul,zero_add]
    exact ⟨Effect.id a,empty_index h⟩
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    obtain ⟨he,hi⟩ := ih hd
    have ht := row_spec he.good (some c.2) (member r)
      (fun g e y => (m.persist a (he.toExtends.trans e)).seen y) (N x)
    have hf := set_effect ht.1.good (buildRows N c.2 xs h).2 x ht.2.fits
    have hc : buildFee N xs + (N x).length * rowFee n + (2*height n+1) =
        buildFee N (x::xs) := by
      unfold buildFee volume
      rw [List.toFinset_cons, sum_insert (by simpa using hn), List.length_cons, Nat.succ_mul,
        Nat.add_mul]
      ring
    exact ⟨((he.thenDo ht.1).thenDo hf).weaken hc.le,
      (hi.persist he.good ht.1.toExtends).add ht.1.good x ht.2⟩

def writePanel (N : Input n) (xs ys : List (Fin n)) (h : Heap n) :=
  let t := writeRow none ys h
  buildRows N t.2.2 xs t.1

theorem panel_written (N : Input n) (xs ys : List (Fin n)) (hx : xs.Nodup) (a : Good h) :
    let u := writePanel N xs ys h
    Effect h u.1 (ys.length * rowFee n + buildFee N xs) ∧
      Index u.1 u.2 (panel N xs ys).1 := by
  have e := row_spec a none (fun _ => true) (fun _ _ _ => rfl) ys
  have t := build_spec N xs hx e.1.good e.2
  exact ⟨e.1.thenDo t.1,t.2⟩

end DyadicRank.Arena
