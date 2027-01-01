import MathProofs.DyadicRank.StoredLiftFlow

/-! The prefix is contiguous, with its value words at odd addresses.
One legality check on a dummy prefix covers every subsequent load. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit.Stream StoredReuse.Machine

def address (i : ℕ) := 1 + 2*i

variable {q : ℕ}

def ports (v : ℕ → ZMod q) : ℕ → Code (ZMod q)
  | 0 => []
  | r+1 => .leaf 0 (v r) :: ports v r

theorem ports_spec (v : ℕ → ZMod q) (r : ℕ) :
    cursor (ports v r) = address r ∧ records (ports v r) = [] ∧
    legal (ports v r) ∧ live (ports v r) = leaves (ports v r) := by
  induction r with
  | zero => exact ⟨rfl,rfl,trivial,rfl⟩
  | succ r ih =>
    simp only [ports,cursor,dst,records,legal,live,leaves,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,
      and_true]
    unfold address
    omega

theorem ports_read (v : ℕ → ZMod q) {i r : ℕ} (hi : i < r) :
    address i ∈ live (ports v r) ∧ values (ports v r) (address i) = v i := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : i = r
    · simp [ports,live,values,dst,eval,(ports_spec v r).1,he]
    obtain ⟨hl,hv⟩ := ih (by omega)
    exact ⟨Finset.mem_insert_of_mem hl, (old_value hl (.leaf 0 (v r))).trans hv⟩

theorem ports_live (v u : ℕ → ZMod q) (r : ℕ) :
    live (ports v r) = live (ports u r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [ports,live,dst,(ports_spec v r).1,(ports_spec u r).1,ih]

theorem substitute (v u : ℕ → ZMod q) (r : ℕ) (t : Code (ZMod q))
    (h : legal (t ++ ports u r)) :
    legal (t ++ ports v r) ∧ live (t ++ ports v r) = live (t ++ ports u r) := by
  have hc := (ports_spec v r).1.trans (ports_spec u r).1.symm
  induction t with
  | nil => exact ⟨(ports_spec v r).2.2.1,ports_live v u r⟩
  | cons a t ih =>
    obtain ⟨hl,he⟩ := ih (legal_tail h)
    constructor
    · cases a with
      | leaf => exact hl
      | gate g =>
        rw [List.cons_append,legal,he]
        exact ⟨hl,h.2⟩
    · rw [List.cons_append,List.cons_append,live,live,same_cursor hc,he]

end DyadicRank.StoredLift
