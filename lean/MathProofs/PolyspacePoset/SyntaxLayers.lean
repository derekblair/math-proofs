import MathProofs.PolyspacePoset.SyntaxFiles

/-! Each additional Pascal or insertion row adds one file producer.
All probes of the previous row refer to its address. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b i j k t : ℕ} {p : Machine.Matrix n} {r : DomainList p} {f : Ask p}

def scalarReadSize (n : ℕ) := querySize n (Machine.field n) (n+1)
def pascalSize (n : ℕ) := litSize n + (scalarReadSize n+scalarReadSize n+pairSize n)
def pascalRowSize (n : ℕ) := fileSize n (Machine.field n) (n+1) (pascalSize n)
def triangleSize (n i : ℕ) :=
  pascalRowSize n + i*(pascalRowSize n+tempSize (scalarRoom n) (scalarRoom n))
def chooseSize (n : ℕ) :=
  triangleSize n n+scalarReadSize n+tempSize (scalarRoom n) (digits n)

theorem local_scalar (hj : j ≤ n) :
    Local (a+scalarRoom n) (scalarQuery n a (n+1) j) (scalarReadSize n) := by
  apply local_query (field_size (n := n) (show j ≤ Machine.field n by unfold Machine.field; omega)).le
  unfold scalarRoom scalarBits
  rw [Nat.succ_mul (n+1)]
  omega

theorem local_scalar_write (h : i ≤ n+1) {x : ℕ → Segment}
    (g : ∀ j < i, Local a (x j) (pascalSize n)) :
    Local a (scalarCode n (n+1) i x) (pascalRowSize n) := by
  refine local_file _ (by rwa [List.length_range]) ?_ (fun j hj => g j (List.mem_range.mp hj))
  intro j hj
  rw [List.mem_range] at hj
  exact (field_size (n := n) (show j ≤ Machine.field n by unfold Machine.field; omega)).le

theorem local_triangle (h : i ≤ n) : Local a (triangleCode n i) (triangleSize n i) := by
  induction i with
  | zero =>
    rw [triangleCode,triangleSize,zero_mul,Nat.add_zero]
    exact local_scalar_write (by omega)
      (fun _ _ => (local_constant n 1).more (Nat.le_add_right ..))
  | succ i ih =>
    have u := ih (by omega)
    refine (u.temp _ _ (q := fun b => scalarCode n (n+1) (i+2) (nextEntry n b))
      (t := pascalRowSize n) ?_).more ?_
    · intro b _
      refine local_scalar_write (by omega) ?_ _ le_rfl
      intro j hj
      cases j with
      | zero => exact (local_constant n 1).more (Nat.le_add_right ..)
      | succ j => exact ((local_scalar (by omega : j ≤ n)).pair
          (local_scalar (by omega : j+1 ≤ n)) false n).more (Nat.le_add_left ..)
    · unfold triangleSize
      rw [Nat.succ_mul i]; omega

theorem local_choose (hi : i ≤ n) (hj : j ≤ n) : Local a (chooseCode n i j) (chooseSize n) :=
  ((local_triangle hi).more (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)).temp
    (scalarRoom n) (digits n) (q := fun b => scalarQuery n b (n+1) j)
    (fun _ _ => local_scalar hj _ le_rfl)

def SmallAsk (a : ℕ) (f : Ask p) (t : ℕ) := ∀ k, k.2.2 ≤ 2*n → Local a (f k) t

def bumpSize (n t : ℕ) := 2*(litSize n+t+pairSize n)+pairSize n+t+pairSize n
def layerSize (n t j : ℕ) :=
  t + j*(boardWriteSize n (bumpSize n t)+tempSize (boardBits n) (digits n))

theorem local_row_table (size : r.length ≤ n) (hi : i ≤ 2*n) (h : SmallAsk a f t) :
    Local a (rowTable r i f) (boardWriteSize n (bumpSize n t)) := by
  refine local_file _ (row_bound r size hi)
    (fun _ hk => (row_tag_length ((row_degree hk).trans hi)).le) ?_
  intro k hk
  have sk := (row_degree hk).trans hi
  have x := (local_constant n k.2.2).pair
    (h (k.1,k.2.1,k.2.2-1) ((Nat.sub_le _ _).trans sk)) true n
  have y := (local_constant n (i-1-k.2.2)).pair (h k sk) true n
  exact ((x.pair y false n).pair (h (k.1,none,k.2.2) sk) false n).more
    (by unfold bumpSize; omega)

theorem local_row_read (b : ℕ) : SmallAsk (b+boardBits n) (rowRead (p := p) b) (boardReadSize n) :=
  fun k hk => local_board (u := (0,k)) ⟨Nat.zero_le _,hk⟩ le_rfl

theorem local_layers (size : r.length ≤ n) (hi : i+j ≤ 2*n) (h : SmallAsk a f t)
    (ready : boardReadSize n ≤ t) :
    SmallAsk a (layersCode r i j f) (layerSize n t j) := by
  induction j generalizing a f with
  | zero => exact fun k hk => (h k hk).more (Nat.le_add_right ..)
  | succ j ih =>
    intro k hk
    have z := local_row_table size (show i+j ≤ 2*n by omega) h
    refine (z.temp (boardBits n) (digits n) (q := fun b => layersCode r i j (rowRead b) k)
      (t := layerSize n t j) ?_).more ?_
    · intro b _
      exact ih (by omega) (fun x hx => (local_row_read b x hx).more ready) k hk _ le_rfl
    · unfold layerSize
      rw [Nat.succ_mul j]; omega

end PolyspacePoset.Store
