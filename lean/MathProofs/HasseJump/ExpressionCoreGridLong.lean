import MathProofs.HasseJump.ExpressionCoreGridLayerRank

/-! # No fixed bound on the number of names in generated hints

Fix both polynomial exponents, the automatic mark limit and the number
of union rounds. For each proposed hint length there is a fixed grid
size on which even one chosen phase requires a longer hint.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (target width)
open Probe (cutRank)
open Cuts.Numeric (code code_length)

variable {p : Poset} {S : Finset (Fin p.code.N)} {L c : ℕ} {H : Hints}

theorem long_hint (hard : Hard p c L S) (give : Identifies p c H S) :
    ∃ z ∈ H, L < z.1.length := by
  obtain ⟨T,mem,le⟩ := give
  have big : L < (code T).length := by
    rw [code_length]
    exact lt_of_not_ge fun small => (hard T small).not_ge le
  rcases List.mem_cons.mp mem with eq|inside
  · have nil : code T = [] := congrArg Prod.fst eq
    rw [nil,List.length_nil] at big
    omega
  exact ⟨_,inside,big⟩

def neededRank (e l b L : ℕ) := max (scale e (max l L)) (b+1)

/-- One family works for both readings. The path can be arbitrarily long. -/
theorem long_required (e l b r L N : ℕ) :
    ∃ p : Poset, N ≤ p.code.N ∧ p.code.height = 2 ∧ Degree p 4 ∧
      ∀ d, width d p ≤ 6*(2^r * neededRank e l b L + 1) + 2 ∧ residual d e l b p ∧
        ∀ H, Layer d e l b r p H → ∃ z ∈ H, L < z.1.length := by
  let k := neededRank e l b L
  let h := 2^r*k+1
  let m := 6*h
  let n := N + threshold (m+2) e (max l L) + threshold (m+2) b 0
  have base : scale e (max l L) ≤ k := le_max_left _ _
  have extra : b+1 ≤ k := le_max_right _ _
  have high : k < h := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  unfold scale at base
  obtain ⟨q,f,adj,len,ht,deg,_,ok⟩ := obstruction (m := m) (h := h) (e := e)
    (l := max l L) rfl (by omega) (by omega) (by omega) n (by unfold n; omega)
  have grid := induced_tail (p := q) f adj
  refine ⟨q,by rw [len]; unfold n; omega,ht,deg,fun d => ?_⟩
  obtain ⟨lo,hi,_,_,keep,_⟩ := ok d
  have excess := overflow (e := b) (l := 0) hi (by rw [len]; unfold n; omega)
  rw [Nat.sub_zero] at excess
  have tooMany (a : ℕ) (enough : k ≤ a) : allowance d b q < mass q a :=
    excess.trans_le (mass_large a (extra.trans enough))
  refine ⟨hi,⟨keep natural (automatic l),tooMany _ (high.le.trans lo)⟩,?_⟩
  rintro hints ⟨t,pres,i,le,_,give⟩
  obtain ⟨A,mem,rank⟩ := high_mark (h := h) (k := k) rfl grid (by omega)
    (Nat.lt_succ_self _) pres le
  have many := overflow (e := e) (l := max l L) hi (by rw [len]; unfold n; omega)
  have hard : Hard q (allowance d e q) (max l L) A := hard_of_rank many (by omega)
  have need : Needs d e l b q A :=
    ⟨fun T small => hard T (small.trans (le_max_left _ _)),tooMany _ rank.le⟩
  exact long_hint (L := L) (fun T small => hard T (small.trans (le_max_right _ _)))
    (give A mem need)

end HasseJump.Clique.Search.Cores.Traces.Grid
