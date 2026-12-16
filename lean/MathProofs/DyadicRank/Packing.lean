import MathProofs.DyadicRank.ImageCount

/-! Fixed-width storage for the routed array. Each cell is encoded by
one double-width word. The header stores the two roots and the count
of construction accesses. The order and input size are parameters. -/
namespace DyadicRank.Arena
open Route Heap
variable {n : ℕ}

def word (n m : ℕ) := Nat.clog 2 (n + setup n m + 1)

abbrev Word (w : ℕ) := Fin (2^w)

def narrow (w x : ℕ) : Word w := ⟨x % 2^w,Nat.mod_lt _ (by positivity)⟩

theorem narrow_ok (w x : ℕ) (h : x < 2^w) : (narrow w x).val = x :=
  Nat.mod_eq_of_lt h

def encode (w : ℕ) (c : Cell) := narrow (2*w) (c.1 + 2^w*c.2)

def decode (w : ℕ) (z : Word (2*w)) : Cell := (z.val % 2^w,z.val / 2^w)

theorem decode_encode (w : ℕ) (c : Cell) (hx : c.1 < 2^w) (hy : c.2 < 2^w) :
    decode w (encode w c) = c := by
  have he : c.1 + 2^w*c.2 < 2^(2*w) := by
    rw [two_mul,pow_add]
    calc
      _ < 2^w + 2^w*c.2 := Nat.add_lt_add_right hx _
      _ = 2^w*(c.2+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  have h := (Nat.div_mod_unique (by positivity : 0 < 2^w)).mpr
    (And.intro (rfl : c.1 + 2^w*c.2 = c.1 + 2^w*c.2) hx)
  rw [decode,encode,narrow_ok _ _ he,h.1,h.2]

structure Packed (w : ℕ) where
  cells : Array (Word (2*w))
  host : Word w
  root : Word w
  ticks : Word w

def save (w : ℕ) (v : Image n) : Packed w :=
  ⟨v.mem.data.map (encode w),narrow w v.host,narrow w v.root,narrow w v.mem.ticks⟩

def restore (n : ℕ) {w : ℕ} (a : Packed w) : Image n :=
  ⟨⟨a.cells.map (decode w),a.ticks.val⟩,a.host.val,a.root.val⟩

theorem array_bound (h : Heap n) (a : Heap.Good h) (i : ℕ) (hi : i < h.data.size) :
    h.fits h.data[i] := by
  have he : h.read (n+i+1) = h.data[i] := by
    have hu : ¬ n+i+1 ≤ n := by omega
    simp [Heap.read,hu,show n+i+1-n-1 = i by omega,hi]
  rw [← he]
  exact a.cells _

theorem array_restore (h : Heap n) (a : Heap.Good h) (w : ℕ) (hw : h.top < 2^w) :
    (h.data.map (encode w)).map (decode w) = h.data := by
  apply Array.ext
  · simp
  · intro i _ hi
    rw [Array.getElem_map,Array.getElem_map]
    have hc := array_bound h a i hi
    exact decode_encode _ _ (hc.1.trans_lt hw) (hc.2.trans_lt hw)

variable {o : Order (Fin n)} {N : Route.Input n} {v : Image n}

theorem Ready.space (a : Ready o N v) : v.mem.data.size ≤ setup n (entries N) :=
  a.good.space.trans a.cost

theorem Ready.fits (a : Ready o N v) : v.mem.top < 2^word n (entries N) :=
  (Nat.lt_succ_of_le (Nat.add_le_add_left a.space n)).trans_le (Nat.le_pow_clog (by decide) _)

theorem roundtrip (a : Ready o N v) : restore n (save (word n (entries N)) v) = v := by
  have ht : v.mem.ticks < 2^word n (entries N) :=
    (Nat.lt_succ_of_le (a.cost.trans (Nat.le_add_left _ n))).trans_le (Nat.le_pow_clog (by decide) _)
  simp only [restore,save,array_restore _ a.good _ a.fits,narrow_ok _ _ ht,
    narrow_ok _ _ (a.whole.bound.trans_lt a.fits),narrow_ok _ _ (a.tree.le.trans_lt a.fits)]

def sizeBits {w : ℕ} (a : Packed w) := (2*a.cells.size+3)*w

theorem packed_size (a : Ready o N v) :
    sizeBits (save (word n (entries N)) v) ≤ (2*setup n (entries N)+3)*word n (entries N) := by
  simp only [sizeBits,save,Array.size_map]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a.space) _)

def compile (o : Order (Fin n)) (N : Route.Input n) := save (word n (entries N)) (build o N)

theorem compiled (o : Order (Fin n)) (N : Route.Input n) :
    Ready o N (restore n (compile o N)) ∧
      sizeBits (compile o N) ≤ (2*setup n (entries N)+3)*word n (entries N) := by
  rw [compile,roundtrip (ready o N)]
  exact ⟨ready o N,packed_size (ready o N)⟩

end DyadicRank.Arena
