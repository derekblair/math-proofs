import MathProofs.PolyspacePoset.PrintTimes

/-! Unroll the falling product used by the base rows.
Each recursive right operand starts one word later. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def fallingOpen (n i j b : ℕ) : Source :=
  .seq::.seq::rawCode (constant n (i-j) b)

theorem raw_fall (n i j b : ℕ) :
    rawCode (fallCode n i j b) =
      pieces j (fun k => fallingOpen n i (j-1-k) (b+k*digits n)) ++
      (rawCode (constant n 1 (b+j*digits n)) ++
        backs j (fun k => productEnd n (b+k*digits n))) := by
  induction j generalizing b with
  | zero => simp [pieces,backs,fallCode]
  | succ j ih =>
    change pairSource (pairSource (rawCode (constant n (i-j) b))
      (rawCode (fallCode n i j (b+digits n)))) (productEnd n b) = _
    rw [ih,pieces_succ,backs_succ,Nat.succ_mul j]
    simp only [fallingOpen,pairSource,List.cons_append,List.append_assoc,Nat.zero_mul,
      Nat.add_zero,Nat.add_sub_cancel,Nat.sub_zero,Nat.succ_mul]
    simp only [Nat.sub_sub,add_assoc,add_comm]

variable {X : Type} {W : Scope X} {n i j b : X → ℕ}

theorem Makes.fall (h : Makes W n) (l : Makes W i) (u : Makes W j) (m : Makes W b) :
    PrintsAt W (fun x => rawCode (fallCode (n x) (i x) (j x) (b x))) := by
  simp only [raw_fall]
  have w := h.digits
  refine PrintsAt.cat (u.loop _ ?_) ((h.constant (Makes.const W 1)
    (m.add (u.mul w))).cat (u.reverseLoop _ ?_))
  · intro c hc
    have e := binding hc j
    have p := (m.pull e).add ((u.index c).mul (w.pull e))
    exact (((h.pull e).constant ((l.pull e).sub (u.reverseIndex hc)) p).cons .seq).cons .seq
  intro c hc
  have e := binding hc j
  exact (h.pull e).productEnd ((m.pull e).add ((u.reverseIndex hc).mul (w.pull e)))

def emptyValue (n len : ℕ) : ValueCode := fun i x y j =>
  combine true n (fallCode n len i) (constant n (if x+y+j = 0 then 1 else 0))

theorem empty_key {m : ℕ} {p : Machine.Matrix m} (k : Key (Point p)) :
    matchKey (labels p) k (none,none,0) =
      if tagCode k.1+tagCode k.2.1+k.2.2 = 0 then 1 else 0 := by
  rcases k with ⟨_|x,_|y,j⟩ <;>
    simp [matchKey,compareKey,both,nullable,natural,same_iff,tagCode]
  split <;> split <;> omega

theorem empty_board {m : ℕ} {p : Machine.Matrix m} (q o : DomainList p) :
    emptyCode q o = boardWrite q o (onKey (emptyValue m o.length)) := by
  unfold emptyCode zeroRows
  simp only [empty_key]
  rfl

theorem Makes.baseRow (h : Makes W n) (l : Makes W i) :
    RowPrinter W (fun x c a u v k => rawCode (emptyValue (n x) (i x) a u v k c)) := by
  intro Y V e f c a u v k m d r t z
  have w := h.pull f
  have flag := ((r.add t).add z).choose (Makes.zero V) (Makes.const V 1)
  have lit := flag.eq (g := fun y => if u y+v y+k y = 0 then 1 else 0)
    (by intro y; split <;> split <;> omega)
  exact ((w.fall (l.pull f) d m).pair (w.constant lit (m.add w.digits))).pair (w.productEnd m)

end PolyspacePoset.Store.Physical.Builder
