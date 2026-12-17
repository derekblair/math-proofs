import MathProofs.PolyspacePoset.BoardScan
import MathProofs.PolyspacePoset.PriceCode
import MathProofs.PolyspacePoset.BoundedChoice

/-! A finite-memory interface for input loading and final output.
The precondition on the histogram is explicit. The intervening
evaluation is a separate theorem about a serial allocation trace. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n b a : ℕ} {p : Machine.Matrix n} {m : Memory}

theorem load_input (h : ∀ i j : Fin n, m (a+addr i j) = p.bits[i][j]) (lo : n*n ≤ a) :
    let r := run (transfer a 0 (n*n)) m
    Input r.mem p ∧ r.ticks = n*n ∧ r.top ≤ a+n*n ∧ (∀ i, n*n ≤ i → r.mem i = m i) := by
  have g := transfer_spec m (a := a) (b := 0) (k := n*n) (.inr (by omega))
  refine ⟨?_,g.ticks,g.top.trans (max_le le_rfl (by omega)),fun i hi =>
    g.stable i (.inr (by omega))⟩
  intro i j
  simpa using (g.copied _ (addr_lt i j)).trans (h i j)

theorem read_poly : Poly readFee := by
  have d := digits_poly
  have m := Poly.var.add (.const 1)
  have g := (d.add (.const 1)).add (m.mul ((d.mul (d.add (.const 44))).add d))
  have t := (Poly.var.add (.const 2)).add (m.mul (((Poly.const 4).mul d).add (.const 2)))
  exact g.add (d.add t)

theorem ideal_poly : Poly (fun n => n*(n+2)+(filterSize n+1)) := by
  have g := Poly.var.mul (Poly.var.add (.const 2))
  have t := Poly.var.mul ((Poly.var.mul (.const 9)).add (.const 11))
  exact g.add ((((Poly.const 5).add (t.add (.const 1))).add (.const 2)).add (.const 1))

def binsFor (p : Machine.Matrix n) := (allBins n (labels p) (numbered p)).out

theorem readout_numbered (p : Machine.Matrix n) : (readout (binsFor p)).out = (execute p).out := by
  have h : (numbered p).length = n := by simp [numbered]
  exact congrArg (fun k => (readout (allBins k (labels p) (numbered p)).out).out) h.symm

theorem first_bound (t : File n ℕ) : firstBin t < 2^(n+1) := by
  apply lt_trans _ (Nat.lt_two_pow_self (n := n+1))
  unfold firstBin
  cases e : (List.range (n+1)).find? (occupiedBit t) with
  | none => exact Nat.zero_lt_succ _
  | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some e)

theorem read_numbered (h : BinsAt m a (binsFor p)) (space : a+(n+1)*digits n ≤ b) :
    let r := run (readCode n a b) m
    let E := extensions (numbered p).toFinset
    let w := b+readFee n
    ∃ j, (∃ x ∈ E, jumps x = j) ∧ (∀ x ∈ E, j ≤ jumps x) ∧
      readBinary (sample r.mem b (digits n)) = E.card ∧
      readBinary (sample r.mem (b+digits n) (n+1)) = j ∧
      r.ticks ≤ readFee n ∧ r.top ≤ w ∧
      bounded w (readCode n a b) (fun i => m i.val) = some (fun i => r.mem i.val,r.ticks) := by
  have g := read_ok h space
  obtain ⟨x,y⟩ := split_holds g.out
  rw [binary_size] at y
  have s := sample_holds x
  have u := sample_holds y
  rw [binary_size] at s
  rw [resultBits,binary_size] at u
  have fit : (readout (binsFor p)).out.1 < 2^digits n := ZMod.val_lt _
  obtain ⟨e,f,i,_⟩ := serial_count.2.2 p
  rw [← readout_numbered] at e f i
  refine ⟨(readout (binsFor p)).out.2,f,i,?_,?_,g.steps,g.extent,bounded_ok _ _ g.extent⟩
  · rw [s,read_binary fit,e]
  · rw [u,read_binary (show (readout (binsFor p)).out.2 < 2^(n+1) from first_bound _)]

end PolyspacePoset.Store
