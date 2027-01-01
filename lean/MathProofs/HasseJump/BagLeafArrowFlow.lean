import MathProofs.HasseJump.BagLeafArrowTree

/-! # Orienting a finite tree towards prescribed occupied sets

Choose one root in the occupied set of a name. Outside that set move
towards this root. Convexity makes the resulting rule independent of
the choice, even at the first step into the occupied set.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {I : Type} {d : I → I → ℕ} {P : I → Prop} {f h : I → I}

def Interval (d : I → I → ℕ) (P : I → Prop) :=
  ∀ i j u, P i → P j → d i u + d u j = d i j → P u

theorem orient (t : Metric d) (cv : Interval d P) (has : ∃ i, P i) :
    ∃ f, Local d f ∧ ∀ i, f i = i ↔ P i := by
  classical
  obtain ⟨r,hr⟩ := has
  have choose (i : I) : ∃ j, (P i → j = i) ∧ (¬P i → d i j = 1 ∧ d r j < d r i) := by
    by_cases p : P i
    · exact ⟨i,fun _ => rfl,fun n => (n p).elim⟩
    obtain ⟨j,a,b⟩ := t.step i r (fun e => p (e.symm ▸ hr))
    exact ⟨j,fun u => (p u).elim,fun _ => ⟨a,b⟩⟩
  choose f s using choose
  have eq (i : I) : f i = i ↔ P i := by
    refine ⟨fun h => ?_,(s i).1⟩
    by_contra n
    have a := ((s i).2 n).2
    rw [h] at a
    exact lt_irrefl _ a
  have step (i : I) (off : f i ≠ i) := (s i).2 (mt (eq i).mpr off)
  refine ⟨f,⟨fun i n => (step i n).1,?_,?_⟩,eq⟩
  · intro i j e miss diff
    obtain ⟨a,b⟩ := step i miss
    have far : d r i < d r j := by
      by_contra! le
      exact diff (t.unique r i _ _ a e b (t.toward r i j e le))
    have rev := (t.sym j i).trans e
    have absent : f j ≠ j := by
      intro fix
      have tri := t.triangle r i j
      exact miss ((eq i).mpr (cv r j i hr ((eq j).mp fix) (by omega)))
    obtain ⟨c,w⟩ := step j absent
    exact t.unique r j _ _ c rev w far
  intro i j e m l
  have ne : i ≠ j := by intro q; rw [q,t.self] at e; omega
  have a := (step i (fun eq => ne (eq.symm.trans m))).2
  have b := (step j (fun eq => ne (l.symm.trans eq))).2
  rw [m] at a
  rw [l] at b
  omega

theorem together (t : Metric d) (a : Local d f) (b : Local d h)
    (meet : ∃ u, f u = u ∧ h u = u) {i j : I} (e : d i j = 1) (first : f i = j) : h j ≠ i := by
  intro second
  obtain ⟨u,y,z⟩ := meet
  have ne : i ≠ j := by intro q; rw [q,t.self] at e; omega
  have l := a.closer t y i (fun eq => ne (eq.symm.trans first))
  have r := b.closer t z j (fun eq => ne (second.symm.trans eq))
  rw [first] at l
  rw [second] at r
  omega

theorem unique_flow (t : Metric d) (a : Local d f) (b : Local d h)
    (same : ∀ i, f i = i ↔ h i = i) (existsFixed : ∃ i, f i = i) : f = h := by
  obtain ⟨r,m⟩ := existsFixed
  funext i
  by_cases p : f i = i
  · exact p.trans ((same i).mp p).symm
  have n := mt (same i).mpr p
  exact t.unique r i _ _ (a.move i p) (b.move i n)
    (a.closer t m i p) (b.closer t ((same r).mp m) i n)

end HasseJump.Frontier.Detour.Leaf.Mark
