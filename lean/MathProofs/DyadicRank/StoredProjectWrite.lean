import MathProofs.DyadicRank.StoredPassBank

/-! A left-to-right sweep on a dirty row. The callback sees the bank
after all earlier writes. It may read the old destination word. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow narrow_ok)

def pos (s w i : ℕ) := s + w*i

theorem pos_succ (s w i : ℕ) : pos s w (i+1) = pos s w i + w := by
  simp only [pos,Nat.mul_succ,Nat.add_assoc]

theorem mono {i j : ℕ} (s w : ℕ) (h : i ≤ j) : pos s w i ≤ pos s w j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

def paintRow (s w : ℕ) (f : ℕ → Bank → ℕ × ℕ) : ℕ → Bank → Bank × ℕ
  | 0, b => (b,0)
  | k+1, b =>
    let z := paintRow s w f k b
    let v := f k z.1
    let r := put w (pos s w k) (narrow w v.1) z.1
    (r.1,z.2 + v.2 + r.2)

variable {s w a q fee : ℕ} {b : Bank} {f : ℕ → Bank → ℕ × ℕ}

def VectorAt (s w : ℕ) (b : Bank) (c : Fin a → ZMod q) :=
  ∀ i : Fin a, (fetch w (pos s w i.val) b).1.val = (c i).val

theorem paint_spec [Fact q.Prime] (hw : q ≤ 2^w)
    (hb : pos s w a ≤ b.size) (c : Fin a → ZMod q)
    (hf : ∀ i : Fin a, ∀ u, Window s (pos s w i.val) b u →
      (f i.val u).1 = (c i).val ∧ (f i.val u).2 ≤ fee) :
    let z := paintRow s w f a b
    Window s (pos s w a) b z.1 ∧ VectorAt s w z.1 c ∧ z.2 ≤ a*(fee+w) := by
  suffices ∀ k ≤ a, let z := paintRow s w f k b
      Window s (pos s w k) b z.1 ∧
      (∀ i : Fin a, i.val < k → (fetch w (pos s w i.val) z.1).1.val = (c i).val) ∧
      z.2 ≤ k*(fee+w) by
    obtain ⟨h,e,p⟩ := this a le_rfl
    exact ⟨h,fun i => e i i.isLt,p⟩
  intro k hk
  induction k with
  | zero => exact ⟨Window.refl ..,fun _ h => by omega,by simp [paintRow]⟩
  | succ k ih =>
    obtain ⟨hz,he,hp⟩ := ih (by omega)
    let z := paintRow s w f k b
    let i : Fin a := ⟨k,hk⟩
    obtain ⟨hv,hf'⟩ := hf i z.1 hz
    have hr : pos s w k + w ≤ z.1.size := by
      rw [hz.size,← pos_succ]
      exact (mono _ _ hk).trans hb
    obtain ⟨hw',hl⟩ := store_spec (narrow w (f k z.1).1) hr
    rw [paintRow,pos_succ]
    refine ⟨(hz.widen le_rfl (Nat.le_add_right ..)).trans
      (hw'.widen (Nat.le_add_right ..) le_rfl),?_,?_⟩
    · intro j hj
      by_cases h : j.val = k
      · have hj' : j = i := Fin.ext h
        subst j
        exact (congrArg Fin.val hl).trans ((narrow_ok _ _ (hv.trans_lt
          ((c i).val_lt.trans_le hw))).trans hv)
      · have hlt : j.val < k := by omega
        have hsep : pos s w j.val + w ≤ pos s w k := by rw [← pos_succ]; exact mono _ _ hlt
        exact (congrArg Fin.val (hw'.read (.inl hsep))).trans (he j hlt)
    · simp only [put_probes,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add hp hf') le_rfl

theorem zero_spec [Fact q.Prime] (hw : q ≤ 2^w) (hb : pos s w a ≤ b.size) :
    let z := paintRow s w (fun _ _ => (0,0)) a b
    Window s (pos s w a) b z.1 ∧ VectorAt s w z.1 (0 : Fin a → ZMod q) ∧ z.2 ≤ a*w := by
  simpa only [zero_add] using paint_spec (f := fun _ _ => (0,0)) (fee := 0)
    hw hb (0 : Fin a → ZMod q) (fun _ _ _ => by simp)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
