import Init.Omega

namespace Residual

theorem three_into_two {α : Type} {a b c u v : α}
    (ha : a=u ∨ a=v) (hb : b=u ∨ b=v) (hc : c=u ∨ c=v) :
    a=b ∨ a=c ∨ b=c := by
  rcases ha with h | h <;> rcases hb with j | j <;> rcases hc with k | k
  all_goals grind

theorem three_distinct_cannot_all_use_same_pair {α : Type} {a b c u v : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a=u ∨ a=v) (hb : b=u ∨ b=v) (hc : c=u ∨ c=v) : False := by
  rcases three_into_two ha hb hc with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

theorem shared_anchor_candidate_unique {ι α : Type} (row : Fin 3 → ι)
    (f : ι → α) (hrow : ∀ i j, row i = row j → i = j)
    (hf : ∀ x y, f x = f y → x = y)
    (adj : Fin 3 → α → Prop)
    (hused : ∀ i, adj i (f (row i)))
    (hdegree : ∀ i u v w, u ≠ v → adj i u → adj i v → adj i w → w=u ∨ w=v)
    (u v : α) (hu : ∀ i, adj i u) (hv : ∀ i, adj i v) : u=v := by
  classical
  by_cases hn : u=v
  · exact hn
  exfalso
  have hslots : ∀ i j, f (row i) = f (row j) → i=j := by
    intro i j h
    exact hrow i j (hf _ _ h)
  exact three_distinct_cannot_all_use_same_pair
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hslots 0 1 h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hslots 0 2 h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hslots 1 2 h))
    (hdegree 0 u v _ hn (hu 0) (hv 0) (hused 0))
    (hdegree 1 u v _ hn (hu 1) (hv 1) (hused 1))
    (hdegree 2 u v _ hn (hu 2) (hv 2) (hused 2))

/-- Three points in a changed triple cannot be covered by two blocks which
    each intersect it in at most one point. This is the local Steiner trade obstruction. -/
theorem two_linear_blocks_do_not_cover_three {α : Type} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P Q : α → Prop)
    (hp : ∀ x y, P x → P y → x = y)
    (hq : ∀ x y, Q x → Q y → x = y)
    (ha : P a ∨ Q a) (hb : P b ∨ Q b) (hc : P c ∨ Q c) : False := by
  rcases ha with h | h <;> rcases hb with j | j <;> rcases hc with k | k
  all_goals first | exact hab (hp _ _ h j) | exact hab (hq _ _ h j) |
    exact hac (hp _ _ h k) | exact hac (hq _ _ h k) |
    exact hbc (hp _ _ j k) | exact hbc (hq _ _ j k)

theorem residual_cardinality (m : Nat) : 9*36*m = 324*m := by omega

theorem pencil_prefix_bound : 9 * (3*3) * (2*2*2) = (648 : Nat) := by decide

#print axioms pencil_prefix_bound
#print axioms three_into_two
#print axioms three_distinct_cannot_all_use_same_pair
#print axioms shared_anchor_candidate_unique
#print axioms two_linear_blocks_do_not_cover_three
#print axioms residual_cardinality
end Residual
