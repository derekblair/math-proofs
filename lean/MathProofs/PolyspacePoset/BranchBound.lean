import MathProofs.PolyspacePoset.BranchRun

/-! Include selection, the physical branch test and matrix
transfer in the exponential time bound. For U, B and C the
conclusion stops at entry to the requested weighted traversal. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

def enterTime (a : ℕ → ℕ) (n : ℕ) := a n+1+(n*n+1)

theorem enter_poly {a : ℕ → ℕ} (h : Poly a) : Poly (enterTime a) :=
  (h.add (.const 1)).add ((Poly.var.mul .var).add (.const 1))

theorem add_entry {n a b t : ℕ} (h : (t : ℚ) ≤ (b : ℚ)*target^n) :
    ((a+t : ℕ) : ℚ) ≤ ((a+b : ℕ) : ℚ)*target^n := by
  have e : (1:ℚ) ≤ target^n := one_le_pow₀ (by unfold target; norm_num)
  push_cast
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) e) h

variable {d p : Device}

def dispatchInput (d p : Device) (s : Sample) : Dispatch d p :=
  .choosing (engineStart d (dimension s.n) (matrixBits s))

def atBranch (s : Sample) (z : Dispatch d p) :=
  if select (points s) = .A then
    ∃ r, z = .counting (.live (dimension s.n) (.run (ready [] r))) ∧
      @answers s.n s.order s.dec r
  else z = .weighted (dimension s.n) ((streamFields s).map Mark.bit)

theorem branch_bound :
    ∃ (d p : Device) (a b : ℕ → ℕ), Poly a ∧ Poly b ∧ ∀ s : Sample, ∃ t z,
      Flight (dispatcher d p) (b s.n) t (dispatchInput d p s) z ∧ atBranch s z ∧
      (t : ℚ) ≤ a s.n*target^s.n := by
  obtain ⟨d,u,v,pu,pv,h⟩ := compile_matches dispatch_bits
  obtain ⟨p,b,pa,pb,g⟩ := price_A_execution
  let w := dispatchSpace v (linkedSpace p b)
  refine ⟨d,p,_,w,(enter_poly pu).add pa,dispatch_space pv pb,?_⟩
  intro s
  have start := dispatch_start (p := p) (h s) (w := w s.n)
    (by unfold w dispatchSpace; omega)
  unfold dispatchBits at start
  by_cases e : select (points s) = .A
  · rw [ite_eq_left ((choose_A s).mpr e),List.map_cons,goTo] at start
    have move := copy_matrix (d := d) (p := p) (dimension s.n) [] (matrixBits s).reverse
      (w := w s.n) (by
        simp only [w,dispatchSpace,dimension,List.length_replicate,List.length_reverse,matrixBits,
          List.length_map,List.length_finRange,List.length_nil]
        omega)
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,
      show (matrixBits s).length = s.n*s.n by simp [matrixBits]] at move
    obtain ⟨t,r,stop,ans,_,pay,sz⟩ := @g s.n s.order s.dec s.data s.reads
    have endRun := count_phase (s := s) (d := d) stop sz (w := w s.n)
      (by unfold w dispatchSpace; omega)
    refine ⟨_,_,(start.trans move).trans endRun,?_,add_entry (pay e)⟩
    rw [atBranch,ite_eq_left e]
    exact ⟨r,rfl,ans⟩
  · rw [ite_eq_right (mt (choose_A s).mp e),List.map_cons] at start
    change Flight _ _ _ _ (Dispatch.weighted (dimension s.n) ((streamFields s).map Mark.bit)) at start
    have a : (0:ℚ) ≤ (rateA b s.n : ℚ)*target^s.n := by unfold target; positivity
    refine ⟨enterTime u s.n+0,_,start.more (by unfold enterTime; omega),?_,add_entry ?_⟩
    · rw [atBranch,ite_eq_right e]
    · simpa only [Nat.cast_zero] using a

end PolyspacePoset.Store.Physical.Builder
