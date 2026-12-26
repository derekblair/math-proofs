import URMRankLoss

namespace URMSignedRank.Fiber
variable {A B : Type}

theorem projected_length (w : Path) : hidden w + (picture w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [hidden,picture,List.length_cons] <;> omega

theorem class_count (p : A → Option ℕ) (q : B → Option ℕ) (w : Chain A B) :
    hidden (w.map (mark (sees p) (sees q))) + (visible p q w).length = w.length := by
  have eq := projected_length (w.map (mark (sees p) (sees q)))
  rw [← (visible_spec p q w).2.2,List.length_map,List.length_map] at eq
  exact eq

/-- The direct cell sign uses the full merged length and only the
number of visible classes in the final row. -/
def cellSign (p : A → Option ℕ) (q : B → Option ℕ) (u : Chain ℕ ℕ) (k : ℕ)
    (w : Chain A B) :=
  if visible p q w = u then (-1 : ℤ)^(w.length-k) else 0

theorem cell_payment (p : A → Option ℕ) (q : B → Option ℕ) (u : Chain ℕ ℕ)
    (k : ℕ) (hk : k ≤ u.length) (w : Chain A B) :
    cellSign p q u k w = payment p q u ((-1 : ℤ)^(u.length-k)) w := by
  by_cases eq : visible p q w = u
  · have len := class_count p q w
    rw [eq] at len
    rw [cellSign,payment,if_pos eq,if_pos eq,← pow_add]
    congr 1
    omega
  · simp only [cellSign,payment,if_neg eq]

end URMSignedRank.Fiber

namespace URMForestLift.Reduction.Summary.Bits.RowJoin
open URMSignedRank.Fiber
variable {b n k m j : ℕ} {A B : Type}
    (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

/-- For a successful join, sum the signs read directly from merged
classes and the emitted row. The local factor occurs only on the right. -/
theorem projected_mass (p : A → Option ℕ) (q : B → Option ℕ) (l : List A) (r : List B)
    (hl : l.filterMap p = restrictL (codeChain s t c))
    (hr : r.filterMap q = restrictR (codeChain s t c)) {z} (hz : combine s t c = some z) :
    ((weave l r).map (cellSign p q (codeChain s t c) (pinCount z.2.2.1))).sum =
      (-1 : ℤ)^(free (l.map (sees p))) * (-1 : ℤ)^(free (r.map (sees q))) * z.2.2.2 := by
  obtain ⟨small,factor⟩ := combine_loss s t c hz
  have eq : cellSign p q (codeChain s t c) (pinCount z.2.2.1) =
      payment p q (codeChain s t c) z.2.2.2 := by
    rw [factor]
    exact funext (cell_payment _ _ _ _ small)
  rw [eq]
  exact chain_mass _ _ _ _ _ _ hl hr

end URMForestLift.Reduction.Summary.Bits.RowJoin
#print axioms URMSignedRank.Fiber.projected_length
#print axioms URMSignedRank.Fiber.class_count
#print axioms URMSignedRank.Fiber.cell_payment
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.projected_mass
