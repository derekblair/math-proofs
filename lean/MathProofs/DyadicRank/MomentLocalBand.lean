import MathProofs.DyadicRank.MomentLocalRank

/-! If the cuts with nonblank reports form an antichain, the
contribution of each such node is additive and has just one power. -/
noncomputable section
namespace DyadicRank.MomentLocal
open MomentTrace (extra)
variable {V : Type} [DecidableEq V] (N : V → List V)

def quiet : ℕ → List V → Prop
  | 0, _ => True
  | d+1, vs => letters N vs = 1 ∧ quiet d (left vs) ∧ quiet d (right vs)

def band : ℕ → List V → Prop
  | 0, _ => True
  | d+1, vs =>
    if letters N vs = 1 then band d (left vs) ∧ band d (right vs)
    else quiet N d (left vs) ∧ quiet N d (right vs)

def tax (k : ℕ) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    if letters N vs = 1 then tax k d (left vs) + tax k d (right vs)
    else 2^(d+1)*(letters N vs ^ k - 1)

variable {N} {d : ℕ} {vs : List V}

theorem mass_blank (h : letters N vs = 1) (d a : ℕ) :
    mass N (d+1) vs a = mass N d (left vs) a + mass N d (right vs) a := by
  rw [mass,h,one_pow,Nat.one_mul]
  exact max_eq_left (Nat.add_le_add (mass_mono N _ _ (Nat.sub_le a 1))
    (mass_mono N _ _ (Nat.sub_le a 1)))

theorem mass_quiet (h : quiet N d vs) (a : ℕ) : mass N d vs a = 2^d := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih =>
    rw [quiet] at h
    rw [mass_blank h.1,ih h.2.1,ih h.2.2,pow_succ,Nat.mul_two]

theorem mass_band (h : band N d vs) (k : ℕ) (hk : 2 ≤ k) :
    mass N d vs k = 2^d + tax N k d vs := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih =>
    rw [band] at h
    rw [tax]
    by_cases he : letters N vs = 1
    · rw [if_pos he] at h ⊢
      rw [mass_blank he,ih h.1,ih h.2,pow_succ 2 d]
      omega
    · rw [if_neg he] at h ⊢
      have hx : extra (k-1) = k := by unfold extra; split <;> omega
      have hb : 1 ≤ letters N vs ^ k := pow_pos (letters_pos N vs) _
      rw [mass,hx,mass_quiet h.1,mass_quiet h.2,mass_quiet h.1,mass_quiet h.2,
        ← Nat.mul_two,pow_succ 2 d,max_eq_right (Nat.le_mul_of_pos_left _ hb)]
      have hid : letters N vs ^ k = 1 + (letters N vs ^ k - 1) := by omega
      conv_lhs => rw [hid,Nat.add_mul,Nat.one_mul,Nat.mul_comm (letters N vs ^ k - 1)]

end DyadicRank.MomentLocal
