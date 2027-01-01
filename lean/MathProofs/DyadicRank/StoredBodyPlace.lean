import MathProofs.DyadicRank.StoredBodyUpdates

/-! After the last reload reuse the start of the bank for the scalar
and one adjoint per old site. Word zero holds the scalar. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit.Stream (get set field set_spec bump)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredLift
variable {q n p w : ℕ} {b : Bank}

def offset (n : ℕ) (x : Site) := x.1*n + x.2

theorem offset_lt {x : Site} (hx : inside p n x) : offset n x < (p+2)*n := by
  have h := Nat.mul_le_mul_right n hx.1
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left hx.2 _).trans_le h

theorem offset_eq {x y : Site} (hx : inside p n x) (hy : inside p n y) :
    offset n x = offset n y ↔ x = y := by
  have hx' := hx.2
  have hy' := hy.2
  constructor
  · intro h
    unfold offset at h
    have he : x.1 = y.1 := by
      rcases Nat.lt_trichotomy x.1 y.1 with h'|h'|h'
      · have := Nat.mul_le_mul_right n h'
        rw [Nat.succ_mul] at this
        omega
      · exact h'
      · have := Nat.mul_le_mul_right n h'
        rw [Nat.succ_mul] at this
        omega
    rw [he] at h
    exact Prod.ext he (Nat.add_left_cancel h)
  · rintro rfl
    rfl

def reset (w : ℕ) : ℕ → Bank → Bank
  | 0, b => b
  | m+1, b => reset w m (set w b (m+1) 0)

theorem reset_spec (m : ℕ) (hb : (m+1)*w ≤ b.size) :
    let t := reset w m b
    t.size = b.size ∧ ∀ i, get w t i = if 0 < i ∧ i ≤ m then 0 else get w b i := by
  induction m generalizing b with
  | zero => exact ⟨rfl,fun i => by rw [ite_eq_right (by omega)]; rfl⟩
  | succ m ih =>
    obtain ⟨hs,hv,ho⟩ := set_spec hb (Nat.two_pow_pos w)
    obtain ⟨hr,he⟩ := ih (((Nat.mul_le_mul_right w (Nat.le_succ _)).trans hb).trans_eq hs.symm)
    refine ⟨hr.trans hs,fun i => ?_⟩
    rw [reset,he]
    by_cases h : i = m+1
    · subst i
      rw [ite_eq_right (by omega),ite_eq_left (by omega),hv]
    · rw [ho i h]
      split <;> split <;> first | rfl | omega

def deposit (w n : ℕ) : Updates q → Bank → Bank × ℕ
  | [], b => (b,0)
  | (x,g) :: xs, b =>
    let t := deposit w n xs (bump w b (offset n x) g)
    (t.1,t.2+2)

theorem deposit_size [NeZero q] (hq : q < 2^w) {xs : Updates q} (h : bounded p n xs)
    (hb : ((p+2)*n+1)*w ≤ b.size) :
    let t := deposit w n xs b
    t.1.size = b.size ∧ t.2 = 2*xs.length ∧ get w t.1 0 = get w b 0 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons z xs ih =>
    obtain ⟨x,g⟩ := z
    have hx : inside p n x := h _ List.mem_cons_self
    have hk := Nat.succ_le_succ (offset_lt hx)
    obtain ⟨hs,_,ho⟩ := set_spec ((Nat.mul_le_mul_right w hk).trans hb)
      ((ZMod.val_lt (field q w b (offset n x+1)+g)).trans hq)
    obtain ⟨he,hl,hz⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (hb.trans_eq hs.symm)
    exact ⟨he.trans hs,by simp only [deposit,bump,hl,List.length_cons,Nat.mul_succ],
      hz.trans (ho 0 (by omega))⟩

end DyadicRank.StoredBody
