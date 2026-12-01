import Lean

namespace EGRP2Local

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Undirected adjacency in the ordinary chordless cycle on labeled seats. -/
abbrev adj {n : Nat} (a b : Fin n) : Prop :=
  a.val ≠ b.val ∧ ((a.val+1)%n = b.val ∨ (b.val+1)%n = a.val)

/-- Interpret the low n bits of a mask as marked seats of the cycle. -/
abbrev mark {n : Nat} (mask : Fin (2^n)) (a : Fin n) : Prop :=
  mask.val.testBit a.val = true

def markedCount {n : Nat} (mask : Fin (2^n)) : Nat :=
  ((List.finRange n).filter (fun a => mask.val.testBit a.val)).length

/-- All H subsets of size ≥4 contain a cycle edge and a third H seat
distinct from both endpoints and nonadjacent to both. -/
theorem six_H_edge_isolated :
    ∀ m : Fin 64, markedCount (n := 6) m ≥ 4 →
      ∃ a b c : Fin 6, mark m a ∧ mark m b ∧ mark m c ∧
        adj a b ∧ c ≠ a ∧ c ≠ b ∧ ¬ adj c a ∧ ¬ adj c b := by decide

/-- Stronger than needed: independence of the at most two marks is not
needed, and the isolated marked seat may be prescribed. -/
theorem seven_H_edge_at_each_P :
    ∀ (m : Fin 128) (c : Fin 7), markedCount (n := 7) m ≤ 2 →
      mark m c →
        ∃ a b : Fin 7, ¬ mark m a ∧ ¬ mark m b ∧
          adj a b ∧ ¬ adj c a ∧ ¬ adj c b := by decide

/-- Any two distinct marked sites in a 6-cycle have at most one common
cyclic neighbor. -/
theorem six_common_flank :
    ∀ p q x y : Fin 6, p ≠ q → adj x p → adj x q →
      adj y p → adj y q → x = y := by decide

/-- At most three positions on a six-cycle can be independent. -/
theorem six_independent_count :
    ∀ m : Fin 64, (∀ a b : Fin 6, mark m a → mark m b → ¬ adj a b) →
      markedCount (n := 6) m ≤ 3 := by decide

/-- At one rung pair we may choose one of the two arcs on either
collar and close with the two rungs. -/
abbrev eight (s t a b : Nat) : Prop :=
  a+b+2 = 8 ∨ a+(t-b)+2 = 8 ∨ (s-a)+b+2 = 8 ∨ (s-a)+(t-b)+2 = 8

/-- The all-small case: both collars have total length 6, the
three local spans are positive and complementary to 4. -/
theorem six_six_collar :
    ∀ a b c : Fin 4, 0 < a.val → 0 < b.val → 0 < c.val →
      a.val+b.val+c.val = 6 →
      eight 6 6 a.val (4-a.val) ∨ eight 6 6 b.val (4-b.val) ∨
        eight 6 6 c.val (4-c.val) := by decide

/-- One heptagon with two hexagons: the shorter collar has length 6
and each of its three local spans is at most 3. -/
theorem six_seven_collar :
    ∀ a b c : Fin 4, 0 < a.val → 0 < b.val → 0 < c.val →
      a.val+b.val+c.val = 6 →
      eight 6 7 a.val (5-a.val) ∨ eight 6 7 b.val (4-b.val) ∨
        eight 6 7 c.val (4-c.val) := by
  intro a b c ha hb hc h
  have h2 : a.val = 2 ∨ b.val = 2 ∨ c.val = 2 := by omega
  rcases h2 with h2 | h2 | h2
  · exact Or.inl (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

theorem six_seven_complement_total (a b c : Fin 4)
    (h : a.val+b.val+c.val = 6) :
    (5-a.val)+(4-b.val)+(4-c.val) = 7 := by omega

/-- Two heptagons: when both collars have length 7, a heptagon whose
complementary spans sum to 5 must use 1 and 4 unless an 8 closes. -/
theorem seven_seven_heptagon :
    ∀ a b : Fin 5, 0 < a.val → 0 < b.val → a.val+b.val = 5 →
      ¬ eight 7 7 a.val b.val →
      (a.val=1 ∧ b.val=4) ∨ (a.val=4 ∧ b.val=1) := by decide

/-- In a cyclic link with the adjacent heptagon at 0, common H seats 3
and 4 would supply distances (2,3) or (3,2) after subtracting one rung. -/
theorem seven_forbidden_seat :
    ∀ i : Fin 7, (i.val=3 ∨ i.val=4) →
      eight 7 7 (i.val-1) (7-i.val-1) := by decide

/-- If position 0 is occupied by the other heptagon and positions 3 and 4
cannot be H, there is no H/P labeling of the remaining six seats with
independent P. This is precisely the final finite link contradiction. -/
theorem adjacent_heptagons_seat_obstruction :
    ∀ m : Fin 128, ¬ mark (n := 7) m 3 → ¬ mark (n := 7) m 4 →
      (∀ a b : Fin 7, a ≠ 0 → b ≠ 0 → ¬ mark m a → ¬ mark m b → ¬ adj a b) →
      False := by decide

#print axioms six_H_edge_isolated
#print axioms seven_H_edge_at_each_P
#print axioms six_common_flank
#print axioms six_independent_count
#print axioms six_six_collar
#print axioms six_seven_collar
#print axioms six_seven_complement_total
#print axioms seven_seven_heptagon
#print axioms seven_forbidden_seat
#print axioms adjacent_heptagons_seat_obstruction

end EGRP2Local
