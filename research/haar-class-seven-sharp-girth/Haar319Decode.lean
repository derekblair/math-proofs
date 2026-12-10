import Haar319Roster
import Haar319RowPilot

namespace Haar319Row
set_option maxHeartbeats 0

private theorem code_split (high base bit low : Nat) :
    high * (base * 2) + (base * bit + low) = base * (2 * high + bit) + low := by
  simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

/-- Every legal tail has a code at its own width, with arbitrary higher bits. -/
theorem extraPorts_cover (w : List (Fin 3)) (prev : Fin 3)
    (hp : Haar319.compatible (some prev) w)
    (hw : Haar319.nonbacktracking w = true) :
    ∃ code < 2^w.length, ∀ high,
      extraPorts (high * 2^w.length + code) prev.val w.length = w.map Fin.val := by
  induction w generalizing prev with
  | nil => exact ⟨0,by decide,fun _ => rfl⟩
  | cons j tail ih =>
    change some prev ≠ some j at hp
    have hj : prev.val ≠ j.val := fun e => hp (congrArg some (Fin.ext e))
    have ht : Haar319.compatible (some j) tail ∧ Haar319.nonbacktracking tail = true := by
      cases tail with
      | nil => exact ⟨trivial,rfl⟩
      | cons k rest => simpa [Haar319.compatible, Haar319.nonbacktracking] using hw
    obtain ⟨low,hlo,hdecode⟩ := ih j ht.1 ht.2
    have hcases : (prev.val + 1) % 3 = j.val ∨ (prev.val + 2) % 3 = j.val := by omega
    have hb : ∃ bit < 2, (prev.val + 1 + bit) % 3 = j.val := by
      rcases hcases with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,by omega⟩
    obtain ⟨bit,hbit,hjval⟩ := hb
    refine ⟨2^tail.length * bit + low, ?_, ?_⟩
    · simp only [List.length_cons, Nat.pow_succ]
      have hc : bit = 0 ∨ bit = 1 := by omega
      rcases hc with h|h <;> simp [h] <;> omega
    · intro high
      simp only [List.length_cons, Nat.pow_succ, code_split, extraPorts, List.map_cons]
      rw [Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlo]
      have hbval : (2 * high + bit + 0) % 2 = bit := by omega
      rw [hbval, hjval, Nat.mul_comm (2 ^ tail.length), hdecode (2 * high + bit)]

/-- Exact coverage of the implementation's height-22 index range. -/
theorem word_cover (w : List (Fin 3)) (len : w.length = 22)
    (hw : Haar319.nonbacktracking w = true) :
    ∃ i < M, word i = w.map Fin.val := by
  cases w with
  | nil => simp at len
  | cons j tail =>
    have hl : tail.length = 21 := by simpa using len
    have ht : Haar319.compatible (some j) tail ∧ Haar319.nonbacktracking tail = true := by
      cases tail with
      | nil => exact ⟨trivial,rfl⟩
      | cons k rest => simpa [Haar319.compatible, Haar319.nonbacktracking] using hw
    obtain ⟨low,hlo,hdecode⟩ := extraPorts_cover tail j ht.1 ht.2
    rw [hl] at hlo hdecode
    have eq : (j.val * 2^21 + low) / 2^21 = j.val := by
      rw [Nat.mul_comm j.val, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero]
    refine ⟨j.val * 2^21 + low, ?_, ?_⟩
    · change j.val * 2097152 + low < 6291456
      change low < 2097152 at hlo
      omega
    · simpa only [word, eq, List.map_cons] using congrArg (j.val :: ·) (hdecode j.val)

/-- The owner certificate implies separation on the literal port words, not
only on the implementation's indices. The full check is a separate goal. -/
theorem decoded_key_injective (shift whereAt : Nat → Nat)
    (h : check shift whereAt (List.range M) = true)
    {a b : List (Fin 3)} (al : a.length = 22) (bl : b.length = 22)
    (an : Haar319.nonbacktracking a = true) (bn : Haar319.nonbacktracking b = true)
    (e : key (endpoint (a.map Fin.val)) = key (endpoint (b.map Fin.val))) : a = b := by
  obtain ⟨i,hi,ea⟩ := word_cover a al an
  obtain ⟨j,hj,eb⟩ := word_cover b bl bn
  have eq := check_injective shift whereAt _ h (List.mem_range.mpr hi) (List.mem_range.mpr hj)
    (by rwa [ea, eb])
  have mapEq : a.map Fin.val = b.map Fin.val := ea.symm.trans (eq ▸ eb)
  clear h al bl an bn e i hi ea j hj eb eq
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at mapEq
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at mapEq
      rw [Fin.ext mapEq.1, ih mapEq.2]

#print axioms extraPorts_cover
#print axioms word_cover
#print axioms decoded_key_injective
end Haar319Row
