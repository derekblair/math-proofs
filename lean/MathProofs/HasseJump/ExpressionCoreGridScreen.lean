import MathProofs.HasseJump.ExpressionCoreGridBase

/-! # A sufficient condition to survive the discovery screen

When the order is connected and all profiles are distinct, a failed
quick test leaves the full order to pay for. Overflow at one below
the true minimum then defeats the exhaustive guard and the rank test,
regardless of the supplied reference and hints.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Frontier.Exact.Blocks
open Profiles (quotient width)
open Parts (part name)
open LocalSupports (ready request residual allowed)
open Probe.Table (improved improved_bounds)

variable {p : Poset} {d : Bool} {e : ℕ}

private theorem whole_part (con : Connected p) (x : Fin p.code.N) :
    ∃ i < p.code.N, part p i = p := by
  let i := label p x.val
  have mem : members p i = List.range p.code.N :=
    List.filter_eq_self.mpr fun j hj => decide_eq_true (con ⟨j,List.mem_range.mp hj⟩ x)
  have len : (part p i).code.N = p.code.N := by
    change (members p i).length = _
    rw [mem,List.length_range]
  have val (a : Fin (part p i).code.N) : (name p i a).val = a.val := by
    change (members p i).getD a.val 0 = a.val
    have lt : a.val < (List.range p.code.N).length := by
      rw [List.length_range,← len]
      exact a.isLt
    rw [mem,List.getD_eq_getElem _ _ lt,List.getElem_range]
  refine ⟨i,label_lt p x,Poset.code_injective (PosetCode.toData_injective (Prod.ext len ?_))⟩
  let f := entry (rowsOf p.code.lt)
  have a := rowsOf_eq_range (part p i).code.lt f (fun u v => by
    have eq : p.code.lt (name p i u) (name p i v) = f (name p i u).val (name p i v).val :=
      (entry_rowsOf p.code (name p i u).isLt (name p i v).isLt).symm
    rw [val,val] at eq
    exact eq)
  have b := rowsOf_eq_range p.code.lt f (fun u v => (entry_rowsOf p.code u.isLt v.isLt).symm)
  have eq := congrArg (fun n => (List.range n).map fun j => (List.range n).map (f j)) len
  exact a.trans (eq.trans b.symm)

private theorem full_request (con : Connected p) (sz : (quotient p).code.N = p.code.N)
    (wide : 3 < width d p) (large : 5 ≤ p.code.N) :
    ready d p = false ∧ residual d p = p.code.N := by
  obtain ⟨i,hi,eq⟩ := whole_part con ⟨0,by omega⟩
  have no : ready d p = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,ready,Saturated.Local.ready_eq,Bool.or_eq_true,Bool.or_eq_true,Exterior.wins_iff]
    rintro ((test | forest) | win)
    · have le := (Two.size_le p _).mp le_rfl i hi
      rw [eq,sz] at le
      have bad := (Two.ceiling_mono (large.trans le)).trans ((Two.test_iff 4 0 p).mp test)
      rw [Two.reserve,pow_zero,mul_one] at bad
      exact (show Two.ceiling 4 < Two.ceiling 5 by decide).not_ge bad
    · exact wide.not_ge (Woods.three p d forest)
    · exact wide.not_ge win.lower
  have le : (request d (part p i)).code.N ≤ residual d p :=
    le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  rw [eq,request,no,Bool.cond_false,sz] at le
  exact ⟨no,Nat.le_antisymm (LocalSupports.residual_size d p) le⟩

theorem survives_any (con : Connected p) (sz : (quotient p).code.N = p.code.N)
    (wide : 3 < width d p) (many : allowance d e p < mass p (width d p - 1))
    (X : Poset → List ℕ) (H : Poset → Hints) : Reduced (Traces.screen d e X H) p := by
  have guide : 3 < (improved d p).1 := wide.trans_le (improved_bounds d p).1
  have huge := many.trans_le (mass_le p _)
  have large : 5 ≤ p.code.N := by
    by_contra bad
    have high : 16 ≤ square d p := Nat.mul_le_mul guide guide
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show p.code.N ≤ square d p by omega)
    exact huge.not_ge (le.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
  obtain ⟨quick,full⟩ := full_request con sz wide large
  have guard : allowed d e (LocalSupports.initial d p) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have le := (LocalSupports.allowed_iff d e (LocalSupports.initial d p)).mp yes
    dsimp only [LocalSupports.initial] at le
    rw [full] at le
    have split : p.code.N ≤ square d p + (p.code.N - square d p) := by omega
    apply huge.not_ge
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) split).trans ?_
    rw [pow_add]
    unfold allowance square
    exact Nat.mul_le_mul_left _ le
  have prune := Bool.eq_false_iff.mpr (mt (Prune.three d p) wide.not_ge)
  have searchWide := wide.trans_le (search_spec d e X p).1
  have bound := (enhanced_spec d e X H p).1
  have fail : (inspect d e X H p).1 = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,inspect_iff]
    exact fun h => h.elim (wide.trans_le bound).not_ge
      (many.trans_le (mass_mono p (Nat.sub_le_sub_right bound 1))).not_ge
  refine ⟨con,sz,?_⟩
  simp only [Traces.screen,pick,Prune.screen,refined,refineTest,Cores.screen,
    Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le]
  exact ⟨prune,⟨⟨quick,guard,guide⟩,searchWide⟩,fail⟩

theorem survives (con : Connected p) (sz : (quotient p).code.N = p.code.N)
    (wide : 3 < width d p) (many : allowance d e p < mass p (width d p - 1))
    (l : ℕ) : remains d e l p :=
  survives_any con sz wide many natural (automatic l)

end HasseJump.Clique.Search.Cores.Traces.Grid
