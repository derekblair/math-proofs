import MathProofs.PrescribedCDC.ContactFields

/-!
# A checked separator for all non-seed terminal comparisons

The arithmetic on bit columns is justified one entry at a time.
At a common leaf there is an explicit witness for contact, a cut
contradiction, or a size gap. No search over all pairs is required.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed
open Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem tiny_profiles : ∀ q ∈ [0,2,15], (profile q).card ≤ 8 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem huge_profiles : ∀ q ∈ [10437,10605,10856,26796,37771], 248 ≤ (profile q).card := by
  decide +kernel

theorem Field.tiny_size {a : Row} {q : ℕ} (f : Field a q) (h : tiny.testBit q = true) :
    a.points.card ≤ 8 := by
  rw [f.points]
  apply tiny_profiles
  simp only [tiny,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true_iff,
    decide_eq_true_eq,or_assoc] at h
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc,eq_comm] using h

theorem Field.huge_size {a : Row} {q : ℕ} (f : Field a q) (h : huge.testBit q = true) :
    248 ≤ a.points.card := by
  rw [f.points]
  apply huge_profiles
  simp only [huge,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true_iff,
    decide_eq_true_eq,or_assoc] at h
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc,eq_comm] using h

theorem cheap_correct {a : Row} {q : ℕ} (f : Field a q) (s : Mask) {k : ℕ}
    (hk : k < 4) (h : (cheap s k).testBit q = true) : a.cap s ≤ k := by
  have rule : ∀ (v : Fin 8) (b : Fin 4),
      (true ^^ (v.val.testBit 2 || (if b.val = 0 then v.val.testBit 0 || v.val.testBit 1
        else if b.val = 1 then v.val.testBit 1 else if b.val = 2 then
        v.val.testBit 0 && v.val.testBit 1 else false))) = true → v.val ≤ b.val := by decide
  apply rule ⟨a.cap s,f.cost s⟩ ⟨k,hk⟩
  have zero : (raw (256 + 3*mask s)).testBit q = (a.cap s).testBit 0 :=
    f.digit s 0 (by decide)
  simp only [cheap,Nat.testBit_xor,Nat.testBit_or,f.bounded,
    f.digit s 2 (by decide)] at h
  dsimp only
  split_ifs at h ⊢ <;>
    simpa only [Nat.testBit_or,Nat.testBit_and,zero,f.digit s 1 (by decide),
      Nat.zero_testBit] using h

theorem is_cut (x : ℕ) : ∃ i j, fromMask x i ≠ fromMask x j := by
  have h : ∀ k : Fin 30, ∃ i j, asMask (k.val+1) i ≠ asMask (k.val+1) j := by decide +kernel
  exact h ⟨((x-256)/4)%30,Nat.mod_lt _ (by decide)⟩

theorem atom_pass {a b : Row} {i j : ℕ} (fa : Field a i) (fb : Field b j)
    (e : Rename) (x : ℕ)
    (l : (atom false (Equiv.refl _) x).testBit i = true)
    (r : (atom true e x).testBit j = true) : a.Pass (b.act e) := by
  intro glue
  unfold atom at l r
  by_cases small : x < 256
  · rw [ite_eq_left small,Equiv.refl_symm,rename_id] at l
    rw [ite_eq_left small] at r
    left
    refine ⟨fromIndex x,?_,mem_image.mpr ⟨rename e.symm (fromIndex x),?_,rename_inv e.symm _⟩⟩
    · rw [fa.points]
      exact mem_filter.mpr ⟨mem_univ _,l⟩
    · rw [fb.points]
      exact mem_filter.mpr ⟨mem_univ _,r⟩
  rw [ite_eq_right small] at l r
  by_cases cut : x < 384
  · rw [ite_eq_left cut] at l r
    have lo : a.cap (fromMask x) ≤ x%4 := cheap_correct fa _ (by omega) l
    have hi : b.cap (fromMask x ∘ e) ≤ 3-x%4 := cheap_correct fb _ (by omega) r
    have bad : 4 ≤ a.cap (fromMask x) + b.cap (fromMask x ∘ e) := glue _ (is_cut x)
    omega
  rw [ite_eq_right cut] at l r
  right
  cases hx : (x == 384) <;> rw [hx] at l r
  · exact .inr (gap_of_sizes (by rw [Row.act_card]; exact fb.tiny_size r) (fa.huge_size l))
  · exact .inl (gap_of_sizes (fa.tiny_size l) (by rw [Row.act_card]; exact fb.huge_size r))

theorem interp_pass {a b : Row} {i j : ℕ} (fa : Field a i) (fb : Field b j)
    (e : Rename) (t : Formula)
    (l : (interp false (Equiv.refl _) t).testBit i = true)
    (r : (interp true e t).testBit j = true) : a.Pass (b.act e) := by
  induction t with
  | atom x => exact atom_pass fa fb e x l r
  | conj x y hx hy =>
    simp only [interp,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,Nat.testBit_and,
      Bool.and_eq_true,Bool.or_eq_true_iff] at l r
    exact r.elim (hx l.1) (hy l.2)
  | disj x y hx hy =>
    simp only [interp,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,Nat.testBit_and,
      Bool.and_eq_true,Bool.or_eq_true_iff] at l r
    exact l.elim (fun h => hx h r.1) (fun h => hy h r.2)

theorem verified_at {a : Row} {q : ℕ} (f : Field a q) {dual : Bool} {e : Rename}
    (h : verify dual e = true) : (interp dual e tree).testBit q = true := by
  have eq : interp dual e tree &&& active = active := eq_of_beq h
  have hit := congrArg (fun n : ℕ => n.testBit q) eq
  simpa only [Nat.testBit_and,f.present,Bool.and_true] using hit

theorem tail_contact {a b : Row} (ha : a ∈ rest) (hb : b ∈ rest) (e : Rename) :
    a.Pass (b.act e) := by
  obtain ⟨i,fa⟩ := field_of_mem ha
  obtain ⟨j,fb⟩ := field_of_mem hb
  exact interp_pass fa fb e tree (verified_at fa check_left) (verified_at fb (check_right e))

end MarkedTreeCut.FivePalette.Register.Packed
