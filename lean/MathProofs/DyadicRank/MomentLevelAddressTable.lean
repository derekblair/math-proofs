import MathProofs.DyadicRank.MomentLevelAddressRead

/-! A nonempty split pays twice for each vertex and copies two
prefixes, regardless of the number of vertices in either child.
An empty branch performs no transfers. -/
noncomputable section
namespace DyadicRank.MomentLevel
variable {n : ℕ}

theorem split_fee {m : ℕ} (hm : 1 ≤ m) (d q : ℕ) :
    2*m+(4*q+2) ≤ m*(4*(q+d+2)) := by
  have hp := Nat.mul_le_mul_right (4*q+2) hm
  rw [Nat.one_mul] at hp
  calc
    _ ≤ 2*m+m*(4*q+2) := Nat.add_le_add_left hp _
    _ = m*(4*q+4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem paint_fee (d : ℕ) (vs : List (Fin n)) (p : List Bool) (t : Fin n → Addr) :
    (paint d vs p t).2 ≤ vs.length*(4*(d+1)*(p.length+d+1)) := by
  induction d generalizing vs p t with
  | zero =>
    have hk : (left vs).length+(right vs).length = vs.length := by
      rw [← List.length_append,join]
    simp only [paint,stamp_fee]
    rw [← Nat.add_mul,hk]
    calc
      _ = vs.length*(2*p.length+4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  | succ d ih =>
    by_cases he : vs = []
    · rw [paint,ite_eq_left he]
      exact Nat.zero_le _
    have hk : (left vs).length+(right vs).length = vs.length := by
      rw [← List.length_append,join]
    have hm : 0 < vs.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp he)
    have hl := ih (left vs) (p ++ [false]) t
    have hr := ih (right vs) (p ++ [true]) (paint d (left vs) (p ++ [false]) t).1
    have hc := Nat.add_le_add hl hr
    simp only [List.length_append,List.length_cons,List.length_nil] at hc
    rw [← Nat.add_mul,hk] at hc
    rw [paint,ite_eq_right he]
    dsimp only
    rw [Nat.add_assoc _ (2*vs.length)]
    exact (Nat.add_le_add hc (split_fee hm d p.length)).trans_eq (by ring)

def addressFee (n d : ℕ) := 4*(d+1)^2*n

theorem addresses_spec (d : ℕ) (o : Order (Fin n)) :
    (addresses d o.vertices).1 = address d o.vertices ∧
      (addresses d o.vertices).2 ≤ addressFee n d := by
  have hl : o.vertices.length = n := by
    rw [← List.toFinset_card_of_nodup o.nodup,o.covers,Finset.card_univ,Fintype.card_fin]
  refine ⟨funext fun x => addresses_read d o.nodup (o.mem x),?_⟩
  unfold addresses
  refine (paint_fee _ _ _ _).trans_eq ?_
  rw [hl,List.length_nil,addressFee]
  ring

end DyadicRank.MomentLevel
