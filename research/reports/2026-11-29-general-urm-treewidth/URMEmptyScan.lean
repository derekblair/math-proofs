import URMHistory
import URMHistorySize

namespace URMForestLift.Reduction
open Finset

namespace Output

theorem resize_dims {d b : ℕ} (h : d = b) (s : Entry d) :
    (resize h s).1 = s.1 ∧ (resize h s).2.1 = s.2.1 := by
  subst b
  exact ⟨rfl,rfl⟩

end Output

namespace Summary.Bits
variable {b n k m : ℕ}
namespace RowJoin

/-- Padded slots are still present in the input to compression. With
no active terminal the *output* has no private vertices or occurrences. -/
theorem empty_scan (a d : Fin b → Bool) (u : V b n k → ℕ)
    (w : Fin m → ℕ ×ₗ Bool) (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))
    {z} (hz : scanSlots a d u w p old = some z) (off : ∀ i, a i = false) :
    z.1 = 0 ∧ z.2.1 = 0 := by
  have empty : terminals n k a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact Bool.false_ne_true ((off i).symm.trans ((terminals_mem a i).mp hx))
  unfold scanSlots Output.runAll Output.emit at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  have le := Output.entry_bound (bag b n k) (terminals n k a) old univ (onBag false d) u w c
  obtain ⟨l,r⟩ := Output.resize_dims (bag_card b n k)
    (Output.entry (bag b n k) (terminals n k a) old univ (onBag false d) u w c)
  have zero : 3 * (terminals n k a).card = 0 := by rw [empty,card_empty,mul_zero]
  exact ⟨l.trans (Nat.eq_zero_of_le_zero (le.1.trans_eq zero)),
    r.trans (Nat.eq_zero_of_le_zero (le.2.trans_eq zero))⟩

end RowJoin

namespace Program

def activity (u : State b) := u.2.2.1

theorem key_active (s : Row b n m) : activity (key s) = s.1 := (canonical_flags s).1

theorem empty_key (s : Row b 0 0) (clean : Clean s) (off : ∀ i, s.1 i = false) :
    key s = key (initial b) := by
  have equal : (decode s).read = (decode (initial b)).read := by
    refine Summary.ext ?_ ?_ ?_ ?_ ?_
    · funext i
      simp [read,decode,initial,off]
    · funext i
      simp [read,decode,initial,(clean.unused i (off i)).1]
    · funext i
      exact Fin.elim0 i
    · funext i
      exact Fin.elim0 i
    · funext i j
      cases i with
      | inl i => simp [read,decode,initial,live,off]
      | inr e => exact Fin.elim0 e
  have eq : canonical s = canonical (initial b) := by
    apply (canonical_eq _ _).mpr
    unfold label
    rw [equal]
  unfold key
  rw [eq]

theorem no_slots {u : State b} (h : Good u) (off : ∀ i, activity u i = false)
    (dims : u.1 = 0 ∧ u.2.1 = 0) : u = key (initial b) := by
  obtain ⟨n,m,s⟩ := u
  change n = 0 ∧ m = 0 at dims
  obtain ⟨rfl,rfl⟩ := dims
  have eq : canonical s = s := h.2.2.2
  have done := empty_key s h.1 off
  unfold key at done
  rw [eq] at done
  exact done

end Program
end Summary.Bits
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Output.resize_dims
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.empty_scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.key_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.empty_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.no_slots
