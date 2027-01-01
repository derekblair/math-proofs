import MathProofs.DyadicRank.StoredLiftPorts

/-! Each doubled row consists of n variable-side ports and n constants.
Read the old half of every row. No copy adjoint enters the answer. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit.Stream StoredUniform StoredReuse.Machine
variable {q n r k : ℕ}

def query (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => if i % (2*n) < n then address i :: query n i else query n i

theorem query_live (v : ℕ → ZMod q) {j : ℕ} (hj : j ∈ query n r) :
    j ∈ live (ports v r) := by
  suffices ∃ i < r, j = address i by
    obtain ⟨i,hi,rfl⟩ := this
    exact (ports_read v hi).1
  induction r with
  | zero => simp [query] at hj
  | succ r ih =>
    have aux (h : j ∈ query n r) : ∃ i < r+1, j = address i := by
      obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
    rw [query] at hj
    split at hj
    · rcases List.mem_cons.mp hj with h|h
      · exact ⟨r,Nat.lt_succ_self _,h⟩
      · exact aux h
    · exact aux hj

theorem query_length (n rows : ℕ) : (query n (rows*(2*n))).length = rows*n := by
  induction rows with
  | zero => simp [query]
  | succ rows ih =>
    have step (j : ℕ) (hj : j ≤ 2*n) :
        (query n (rows*(2*n)+j)).length = rows*n + min j n := by
      induction j with
      | zero => simp [ih]
      | succ j h =>
        rw [Nat.add_succ,query,Nat.mul_add_mod_of_lt hj]
        split
        · rw [List.length_cons,h (by omega)]
          omega
        · rw [h (by omega)]
          omega
    rw [Nat.succ_mul rows (2*n),Nat.succ_mul rows n,step _ le_rfl,min_eq_right (by omega)]

def dot (d : ℕ → ZMod q) : List ℕ → List (ZMod q) → ZMod q
  | i :: is, z :: zs => d i * z + dot d is zs
  | _, _ => 0

theorem dot_pair (v d g : ℕ → ZMod q)
    (hz : ∀ i < r, n ≤ i % (2*n) → d (address i) = 0) :
    dot d (query n r) ((query n r).map g) = pair (leaves (ports v r)) d g := by
  induction r with
  | zero => simp [query,ports,leaves,dot,pair]
  | succ r ih =>
    have hn : cursor (ports v r) + 0 ∉ leaves (ports v r) := fun hj =>
      old (leaves_live hj) (.leaf 0 (v r)) rfl
    have prev := ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    rw [ports,leaves,pair,Finset.sum_insert hn,Nat.add_zero,(ports_spec v r).1,query]
    split
    · rw [List.map_cons,dot,prev]
      rfl
    · rename_i h
      rw [Nat.add_zero (address r),hz r (Nat.lt_succ_self r) (Nat.le_of_not_lt h),zero_mul,zero_add]
      exact prev

theorem dot_reply (v d : ℕ → ZMod q) (t : Code (ZMod q))
    (h : legal (t ++ ports v r)) (hk : k ∈ live (t ++ ports v r))
    (hd : ∀ j, address r ≤ j → d j = 0)
    (hz : ∀ i < r, n ≤ i % (2*n) → d (address i) = 0) :
    dot d (query n r) (reply t k (query n r) (ports v r)).2 =
      flow d (t ++ ports v r) k := by
  unfold reply
  dsimp only
  rw [dot_pair v d _ hz, ← skip_literals (ports v r) t d _
    (by rw [(ports_spec v r).1]; exact hd)]
  exact flow_pair h hk d

end DyadicRank.StoredLift
