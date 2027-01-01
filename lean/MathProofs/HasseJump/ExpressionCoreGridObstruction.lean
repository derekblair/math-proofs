import MathProofs.HasseJump.ExpressionCoreGridBalance
import MathProofs.HasseJump.ExpressionCoreGridGrowth
import MathProofs.HasseJump.ExpressionCoreGridOrderExact
import MathProofs.HasseJump.ExpressionCoreGridScreen
import MathProofs.HasseJump.ExpressionCoreGridExactParts

/-! # Short membership hints cannot cover every optimum

The same height-two order defeats both readings simultaneously, even if
the reference permutation and the supplied hints differ. A larger fixed
exponent suffices to solve each fixed grid size.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (width target quotient)
open Probe (cutRank)

variable {m n h e l : ℕ} {p : Poset}

theorem induced_tail (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
    (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) : Induced p m :=
  ⟨fun x => f (.inl x),fun _ _ eq => Sum.inl.inj (f.injective eq),
    fun x y => adj (.inl x) (.inl y)⟩

/-- The upper bound and label of a presentation need not be optimal. -/
def Blocked (d : Bool) (e l h : ℕ) (p : Poset) :=
  ∀ j, ∀ t : Term (Fin p.code.N) (Fin j), t.Presents d (target d p) →
    ∃ S, Occurs t S ∧ h ≤ cutRank (target false p) S ∧ Hard p (allowance d e p) l S

theorem blocks (size : m = 6*h) (large : 4 ≤ h) (room : l/2 + (e+1) ≤ h)
    (gap : e+2 ≤ h) (grid : Induced p m) (con : Connected p)
    (sz : (quotient p).code.N = p.code.N) (d : Bool) {k : ℕ}
    (le : width d p ≤ k) (big : threshold k e l ≤ p.code.N) :
    h ≤ width d p ∧ Blocked d e l h p ∧ remains d e l p ∧
      ∀ X H, Reduced (Traces.screen d e X H) p := by
  have many := overflow le big
  have bound := lower size (by omega) grid d
  have massBig : allowance d e p < mass p (width d p - 1) :=
    (many.trans_le (Nat.choose_le_choose _ (Nat.sub_le _ _))).trans_le
      (mass_large _ (by omega))
  have keep := survives_any con sz (by omega) massBig
  exact ⟨bound,fun _ _ => forced size (by omega) grid many room,
    keep natural (automatic l),keep⟩

/-- Fixed dimensions, arbitrary tail length above the explicit threshold. -/
theorem obstruction (size : m = 6*h) (large : 4 ≤ h) (room : l/2 + (e+1) ≤ h)
    (gap : e+2 ≤ h) (n : ℕ) (big : threshold (m+2) e l ≤ m*m+n) :
    ∃ (p : Poset) (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N),
      (∀ x y, target false p (f x) (f y) ↔ Tail x y) ∧
      p.code.N = m*m+n ∧ p.code.height = 2 ∧ Degree p 4 ∧
      (∃ x, (neighbors (target false p) x).card = 4) ∧
      ∀ d, h ≤ width d p ∧ width d p ≤ m+2 ∧ Blocked d e l h p ∧
        remains d e l p ∧ (∀ X H, Reduced (Traces.screen d e X H) p) ∧
        Light d (m+2) ((m+2)*20) p := by
  obtain ⟨q,f,adj,con,sz,ht,deg,top,len⟩ := full_family m n (by omega)
  refine ⟨q,f,adj,len,ht,deg,top,fun d => ?_⟩
  have upper : width d q ≤ m+2 := by
    simpa only [max_eq_right (show 1 ≤ m by omega)] using linear_palette (p := q) f adj d
  obtain ⟨a,b,c,r⟩ := blocks size large room gap (induced_tail f adj) con sz d upper
    (by rwa [len])
  exact ⟨a,upper,b,c,r,light_fixed upper deg⟩

def scale (e l : ℕ) := max 4 (max (e+2) (l/2+(e+1)))

theorem unbounded (e l N : ℕ) :
    ∃ p : Poset, N ≤ p.code.N ∧ p.code.height = 2 ∧ Degree p 4 ∧
      ∀ d, scale e l ≤ width d p ∧ width d p ≤ 6*scale e l + 2 ∧
        Blocked d e l (scale e l) p ∧ remains d e l p := by
  let m := 6*scale e l
  let n := N + threshold (m+2) e l
  obtain ⟨q,_,_,eq,ht,deg,_,ok⟩ := obstruction (m := m) (h := scale e l) (e := e) (l := l)
    rfl (by unfold scale; omega) (by unfold scale; omega) (by unfold scale; omega) n
    (by unfold n; omega)
  refine ⟨q,by rw [eq]; unfold n; omega,ht,deg,fun d => ?_⟩
  obtain ⟨a,b,c,r,_⟩ := ok d
  exact ⟨a,b,c,r⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
