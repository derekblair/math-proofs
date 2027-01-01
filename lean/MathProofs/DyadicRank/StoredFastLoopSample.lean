import MathProofs.DyadicRank.StoredFastLoopField
import MathProofs.DyadicRank.StoredFastLoopHits

/-! Compare the in-place column sum on hit keys with a column of the
transformed panel. The panel uses zero columns outside the target shore. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {q n : ℕ} {xs : List ℕ} {N : Rows} {t : Shore}
variable [Fact q.Prime]

def supports (n : ℕ) (N : Rows) (t : Shore) (x : ℕ) :=
  Finset.univ.filter fun j : Fin n => hit t (N x) j.val

def panel (K : Type) [Zero K] [One K] (n : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  StoredPivot.mat K (fun i : Fin xs.length => supports n N t (xs.get i))

def keys (N : Rows) (t : Shore) (xs : List ℕ) :=
  (inspect N t xs.length xs 0).keys

theorem fold_eq (f : ℕ → ZMod q) (z : ZMod q) (ks : List ℕ) :
    ks.foldl (fun w k => (w+(f k).val)%q) z.val = (z + (ks.map f).sum).val := by
  induction ks generalizing z with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, ← ZMod.val_add, ih, List.map_cons, List.sum_cons, add_assoc]

def coeff (m : Array ℕ) (a i k : ℕ) : ZMod q := cell m (i*a+k)

theorem dot {m : Array ℕ} {P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)}
    (hn : simple N xs) (hm : Holds m P) (i : Fin xs.length) (j : Fin n) :
    ((fibre xs.length j.val (keys N t xs)).map
      (fun k => coeff (q := q) m xs.length i.val (k%xs.length))).sum =
      (P * panel (ZMod q) n N t xs) i j := by
  rw [keys, fibre_sum _ _ _ hn (by simp), Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  simp [coeff, hm i u, panel, StoredPivot.mat, supports, mul_ite]

theorem sample_eq {m : Array ℕ} {P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)}
    {c : List ℕ} (hn : simple N xs) (hm : Holds m P) (j : Fin n)
    (hc : c.Perm (fibre xs.length j.val (keys N t xs))) (i : Fin xs.length) :
    cell (sample q xs.length m c) i.val = ((P * panel (ZMod q) n N t xs) i j).val := by
  let f := fun k => coeff (q := q) m xs.length i.val (k%xs.length)
  have he (k : ℕ) : (f k).val = cell m (i.val*xs.length + k%xs.length) := by
    let y : Fin xs.length := ⟨k%xs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    change ((cell m (i.val*xs.length+y.val) : ZMod q)).val = cell m (i.val*xs.length+y.val)
    rw [hm i y, ZMod.natCast_zmod_val]
  have h := fold_eq f 0 c
  rw [ZMod.val_zero, zero_add, (hc.map f).sum_eq, dot hn hm i j] at h
  simp only [he] at h
  rw [sample,read_cell _ _ i.isLt]
  exact h

end DyadicRank.StoredBit.FastLoop.Pivot
