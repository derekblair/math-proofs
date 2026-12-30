import MathProofs.DyadicRank.StoredHitScan

/-! Generate both address vectors by increments. The last increment
lands on the exclusive end of a column or of the whole matrix. -/
noncomputable section
namespace DyadicRank.StoredBank
section Walk
variable {I : Type} [DecidableEq I] {A b c : ℕ}

def walk (A stride : ℕ) : List I → ℕ → (I → ℕ) × ℕ
  | [], _ => (fun _ => 0,0)
  | i::is, c =>
    let a := Bits.adc A c stride 0
    let r := walk A stride is a.1
    (fun x => if i = x then c else r.1 x,a.2+r.2)

theorem walk_spec (xs : List I) (h : c+xs.length*b < 2^A) :
    (walk A b xs c).2 = xs.length*A ∧
    ∀ x ∈ xs, (walk A b xs c).1 x = c+xs.idxOf x*b := by
  induction xs generalizing c with
  | nil => simp [walk]
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul] at h
    have ha := Bits.adc_spec A c b 0 (by omega) (by omega) (by decide)
    obtain ⟨ht,he⟩ := ih (c := c+b) (by omega)
    simp only [walk,ha,Nat.add_zero,ht,List.length_cons]
    refine ⟨by rw [Nat.succ_mul,Nat.add_comm],?_⟩
    intro x hx
    by_cases e : i = x
    · subst x
      simp
    · rw [ite_eq_right e,he x ((List.mem_cons.mp hx).resolve_left (Ne.symm e))]
      simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right e,Nat.succ_mul]
      omega

end Walk

open StoredPivot (order order_length)
open StoredHit (row)
variable {I : Type} [LinearOrder I] [Fintype I] {A b c : ℕ}

def base (b c : ℕ) (i : I) := c+(order I).idxOf i*(Fintype.card I*b)

def offsets (I : Type) [LinearOrder I] [Fintype I] (A b c : ℕ) :=
  let x := walk A b (order I) 0
  let y := walk A (Fintype.card I*b) (order I) c
  (x.1,y.1,x.2+y.2)

theorem offsets_spec (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A) :
    offsets I A b c = (row b,base b c,Fintype.card I*A+Fintype.card I*A) := by
  have hu : 0+(order I).length*b < 2^A := by
    rw [order_length,Nat.zero_add]
    have hd : Fintype.card I ≤ Fintype.card I * Fintype.card I := by nlinarith
    rw [← Nat.mul_assoc] at hc
    exact (Nat.mul_le_mul_right b hd).trans_lt (by omega)
  obtain ⟨hx,ex⟩ := walk_spec (order I) hu
  obtain ⟨hy,ey⟩ := walk_spec (order I) (by rw [order_length]; exact hc :
    c+(order I).length*(Fintype.card I*b) < 2^A)
  have hr : (walk A b (order I) 0).1 = row b := by
    funext i
    rw [ex i (by simp [order]),Nat.zero_add]
    rfl
  have hb : (walk A (Fintype.card I*b) (order I) c).1 = base b c :=
    funext fun i => ey i (by simp [order])
  rw [offsets,hr,hb,hx,hy,order_length]

end DyadicRank.StoredBank
