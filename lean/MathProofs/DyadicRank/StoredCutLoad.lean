import MathProofs.DyadicRank.StoredCutVolume
import MathProofs.DyadicRank.MomentShoreDigits

/-! Uniform estimates retain the smaller of the full power and
linear reconstruction in the largest rectangle. The exact load
also works for highly nonuniform ranks. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {n p k r D H : ℕ} {N : Fin n → List (Fin n)}

theorem volume_le {S R : ℕ} (hs : S ≤ n) (hr : R ≤ D) :
    volume S p R ≤ volume n p D :=
  min_le_min (Nat.pow_le_pow_left hr p) (Nat.mul_le_mul (Nat.succ_le_succ hs) hr)

theorem sizes (vs : List (Fin n)) (hn : vs.Nodup) :
    (left vs).toFinset.card + (right vs).toFinset.card = vs.length := by
  rw [← card_union_of_disjoint (shores hn).2.2,← Hier.partition vs,
    List.toFinset_card_of_nodup hn]

theorem load_step {l m x y i j d : ℕ} (hh : 1 ≤ H)
    (ha : x+5*H ≤ (2*d*l+6*2^d)*H) (hb : y+5*H ≤ (2*d*m+6*2^d)*H)
    (hi : i ≤ H) (hj : j ≤ H) :
    x+y+3+(l+m+1)*(i+j)+5*H ≤ (2*(d+1)*(l+m)+6*2^(d+1))*H := by
  have hc := Nat.mul_le_mul_left (l+m+1) (Nat.add_le_add hi hj)
  calc
    _ ≤ (x+5*H)+(y+5*H)+2*(l+m)*H := by
      rw [show (l+m+1)*(H+H) = 2*(l+m)*H+2*H by ring] at hc
      omega
    _ ≤ _ := (Nat.add_le_add_right (Nat.add_le_add ha hb) _).trans_eq (by rw [pow_succ]; ring)

set_option maxHeartbeats 1000000 in
theorem load_le (d : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (hr : bounded (Sparse.host N) r d vs)
    (hk : k+(d+1)*r+1 ≤ D) (hh : 1 ≤ H) (hv : volume n p D ≤ H) :
    load N p d vs k + 5*H ≤ (2*d*vs.length+6*2^d)*H := by
  induction d generalizing vs k with
  | zero => simp only [load,mul_zero,zero_mul,zero_add,pow_zero,mul_one]; omega
  | succ d ih =>
    obtain ⟨hi,hj,hl,ht⟩ := Sparse.split_bounds hr
    obtain ⟨hx,hy,h₁,h₂⟩ := widths hi hj hk
    have ha := ih (vs := left vs) (k := _) (shores hn).1 hl hx
    have hb := ih (vs := right vs) (k := _) (shores hn).2.1 ht hy
    have hs : (left vs).toFinset.card+(right vs).toFinset.card ≤ n := by
      rw [sizes vs hn,← List.toFinset_card_of_nodup hn]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have he := load_step hh ha hb ((volume_le hs h₁).trans hv) ((volume_le hs h₂).trans hv)
    rw [← List.length_append,join] at he
    rw [load]
    simpa only [sizes vs hn,rank] using he

def stretch (d p : ℕ) := (2*d+12)*(d+2)^p

theorem load_root (o : Order (Fin n)) (hr : bounded (Sparse.host N) r (depth o) o.vertices)
    (hp : 1 ≤ r) :
    load N p (depth o) o.vertices 0 ≤ (n+1)*volume n p r*stretch (depth o) p := by
  let d := depth o
  let D := (d+2)*r
  have hd : 0+(d+1)*r+1 ≤ D := by unfold D; rw [Nat.succ_mul (d+1)]; omega
  have hv : 1 ≤ volume n p D :=
    le_min (one_le_pow₀ (by omega : 1 ≤ D)) (Nat.mul_pos (Nat.succ_pos n) (by omega))
  have hw := load_le d o.vertices o.nodup hr hd hv le_rfl
  rw [Arena.length_eq] at hw
  have hx : 2*d*n+6*2^d ≤ (n+1)*(2*d+12) := by
    have ht : 2^d ≤ (n+1)*2 := MomentShore.tree_rows o
    rw [show (n+1)*(2*d+12) = 2*d*n+2*d+12*(n+1) by ring]
    omega
  have hy : volume n p D ≤ volume n p r*(d+2)^p := by
    unfold volume
    rcases Nat.eq_zero_or_pos p with h | h
    · subst p
      simp only [pow_zero,mul_one]
      exact (min_le_left _ _).trans (le_min le_rfl (Nat.mul_pos (Nat.succ_pos n) hp))
    rcases le_total (r^p) ((n+1)*r) with hc | hc
    · rw [min_eq_left hc]
      exact (min_le_left _ _).trans_eq (by unfold D; rw [mul_pow,mul_comm])
    · rw [min_eq_right hc]
      have he : d+2 ≤ (d+2)^p := (pow_one _).symm.le.trans
        (Nat.pow_le_pow_right (by omega) h)
      exact (min_le_right _ _).trans ((show (n+1)*D = (n+1)*r*(d+2) by unfold D; ring).le.trans
        (Nat.mul_le_mul_left _ he))
  exact (Nat.le_add_right _ _).trans (hw.trans ((Nat.mul_le_mul hx hy).trans_eq
    (by unfold stretch d; ring)))

end DyadicRank.StoredCut
