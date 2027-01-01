import MathProofs.DyadicRank.StoredReusePlay

/-! The exact transfers plus a field allowance of six per binary
gate. A call also initializes the port pairs and reads requested
adjoints. Installation is paid once. -/
namespace DyadicRank.StoredReuse.Machine
open StoredBit.Stream
open StoredBit (products)
variable {q : ℕ} {p t : Code (ZMod q)}

def transfers (t : Code (ZMod q)) :=
  10*t.length + 9*(records t).length + 2*products (records t) + 2

def fee (t p : Code (ZMod q)) (n : ℕ) :=
  transfers t + 6*(records t).length + 2*p.length + n

theorem sizes (t : Code (ZMod q)) :
    products (records t) ≤ (records t).length ∧ (records t).length ≤ t.length := by
  induction t with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons u t ih =>
    have hu : mulCost u ≤ binary u ∧ binary u ≤ 1 := by
      cases u with
      | leaf => exact ⟨le_rfl,Nat.zero_le _⟩
      | gate a => cases h : a.coeff <;> simp [mulCost, binary, h, StoredBit.weight]
    rw [products_cons, gates, List.length_cons]
    omega

theorem pair_count (p : Code (ZMod q)) : 2*p.length + 1 ≤ cursor p := by
  induction p with
  | nil => exact le_rfl
  | cons u p ih =>
    have := start_le u (cursor p)
    rw [cursor,List.length_cons]
    omega

theorem descriptor_count (hs : spaced p t) :
    cursor p + 6*t.length ≤ cursor (t ++ p) := by
  induction t with
  | nil => exact le_rfl
  | cons u t ih =>
    have := hs.2
    have := ih hs.1
    rw [slot_end,List.length_cons]
    omega

theorem fee_le (hs : spaced p t) (n : ℕ) : fee t p n ≤ 5*cursor (t ++ p) + n := by
  have := pair_count p
  have := descriptor_count hs
  have := sizes t
  unfold fee transfers
  omega

end DyadicRank.StoredReuse.Machine
