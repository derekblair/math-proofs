import URMPostorderSeeds
import URMContributions

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b : ℕ}

/-- Before aggregation, a unit-price seed needs only its destination,
one bit for selection and one bit for the sign. -/
abbrev TokenWord (b : ℕ) := Address b × Bool × Bool

def tokenWord (x : State b × Value ℤ) : TokenWord b :=
  (locate x.1,decide (x.2.1 = 1),decide (x.2.2 = -1))

def expandWord (d w : ℕ) (x : TokenWord b) : Item b d w :=
  (x.1,if x.2.1 then 1 else 0,fun i =>
    if i.val = (if x.2.1 then 1 else 0) then (if x.2.2 then -1 else 1) else 0)

def SeedShape (x : State b × Value ℤ) : Prop :=
  (x.2.1 = 0 ∨ x.2.1 = 1) ∧ (x.2.2 = 1 ∨ x.2.2 = -1)

private theorem unit_sign (n : ℕ) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    (-1 : ℤ)^n * z = 1 ∨ (-1 : ℤ)^n * z = -1 := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hz
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    rcases ih with eq|eq <;> simp [eq]

private theorem signs_of_contribution {x : State b × Value ℤ} {a : Fin b → Bool} {p z : ℤ}
    (h : Contribution x a p z) (hp : p = 0 ∨ p = 1) (hz : z = 1 ∨ z = -1) :
    SeedShape x := by
  obtain ⟨i,eq⟩ := h.factor
  exact ⟨h.score.symm ▸ hp,eq.symm ▸ unit_sign i z hz⟩

/-- No assumptions about reachability or clean operands are needed. -/
theorem seeds_shape (u v : State b) (k : Kind b) {x : State b × Value ℤ}
    (hx : x ∈ seeds u v k) : SeedShape x := by
  rcases k with _|i|i|⟨i,j,r,a⟩|side
  · rw [seeds,List.mem_singleton] at hx
    subst x
    exact ⟨.inl rfl,.inl rfl⟩
  · exact signs_of_contribution (intro_contribution i u hx) (.inl rfl) (.inl rfl)
  · exact signs_of_contribution (drop_contribution i u hx) (.inl rfl) (.inl rfl)
  · rcases edge_contribution (1 : ℤ) i j r a 1 u hx with ⟨_,h⟩|⟨_,_,_,h⟩
    · exact signs_of_contribution h (.inl rfl) (.inl rfl)
    · exact signs_of_contribution h (.inr rfl) (.inr rfl)
  · exact signs_of_contribution (join_contribution u v hx).2 (.inl rfl) (.inl rfl)

/-- Widening uses no arithmetic on the address or coefficients.
When d = 0 the degree-one term is omitted in both representations. -/
theorem expand_token (d w : ℕ) (x : State b × Value ℤ) (h : SeedShape x) :
    expandWord d w (tokenWord x) = seedWord (directory b) d w x := by
  rcases h with ⟨h|h,g|g⟩ <;> simp [expandWord,tokenWord,seedWord,directory,h,g]

theorem expand_seeds (d w : ℕ) (u v : State b) (k : Kind b) :
    ((seeds u v k).map tokenWord).map (expandWord d w) =
      (seeds u v k).map (seedWord (directory b) d w) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact expand_token d w x (seeds_shape u v k hx)

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.tokenWord
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.expandWord
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seeds_shape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.expand_token
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.expand_seeds
