import MathProofs.DyadicRank.StoredProjectUpdate
import MathProofs.DyadicRank.StoredPassFactor

/-! Recover one full coefficient row from consecutive records. The
target read from a record determines the support queries. No vector
or row of the panel is passed to the program. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)

def walk (q n x m base s i : ℕ) (l : Frame) : ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, b => (b,0)
  | k+1, r, b =>
    let j := fetch l.w (start l (.record (r*(l.a+1)))) b
    let u := if j.1.val < n then updateRow q x m base s i r j.1.val l b else (b,0)
    let z := walk q n x m base s i l k (r+1) u.1
    (z.1,j.2+u.2+z.2)

variable {q x n m base s r k : ℕ} [Fact q.Prime] {l : Frame} {h : Store} {b : Bank}
  {A : Matrix (Fin x) (Fin n) (ZMod q)} {B : Matrix (Fin l.a) (Fin n) (ZMod q)}
  {c : Fin l.a → ZMod q}

set_option maxHeartbeats 800000 in
theorem walk_spec (hw : q ≤ 2^l.w) (hs : limit l ≤ s) (hb : pos s l.w l.a ≤ b.size)
    (hp : Sources base m l h b A B) (hv : VectorAt s l.w b c) (hr : r+k ≤ l.a) (i : Fin x) :
    let z := walk q n x m base s i.val l k r b
    Window s (pos s l.w l.a) b z.1 ∧ VectorAt s l.w z.1 (recover h B (A i) k r c) ∧
      z.2 ≤ k*(l.w+updateFee m l) := by
  induction k generalizing b r c with
  | zero => exact ⟨Window.refl ..,hv,Nat.zero_le _⟩
  | succ k ih =>
    have hlt : r < l.a := by omega
    have hk : r*(l.a+1) < l.a*(l.a+1) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos _)
    have he := (hp _ b (Window.refl _ (limit l) b)).2.2 _ hk
    unfold peek at he
    simp only [walk,he,fetch_probes,recover,Nat.succ_mul,
      Nat.add_comm (k*(l.w+updateFee m l))]
    split
    next hj =>
      obtain ⟨hu,hv',hc⟩ := update_spec hw hs hb hp hv hlt i ⟨_,hj⟩
      obtain ⟨hz,hv'',hd⟩ := ih (hb.trans_eq hu.size.symm) (hp.keep hs hu) hv'
        (r := r+1) (by omega)
      exact ⟨hu.trans hz,hv'',Nat.add_le_add (Nat.add_le_add le_rfl hc) hd⟩
    next hj =>
      obtain ⟨hz,hv',hd⟩ := ih hb hp hv (r := r+1) (by omega)
      exact ⟨hz,hv',Nat.add_le_add (Nat.add_le_add le_rfl (Nat.zero_le _)) hd⟩

def makeRow (q n x m base s i k : ℕ) (l : Frame) (b : Bank) :=
  let u := paintRow s l.w (fun _ _ => (0,0)) l.a b
  let z := walk q n x m base s i l k 0 u.1
  (z.1,u.2+z.2)

def rowFee (m k : ℕ) (l : Frame) := l.a*l.w + k*(l.w+updateFee m l)

theorem row_spec (hw : q ≤ 2^l.w) (hs : limit l ≤ s) (hb : pos s l.w l.a ≤ b.size)
    (hp : Sources base m l h b A B) (hk : k ≤ l.a) (i : Fin x) :
    let z := makeRow q n x m base s i.val k l b
    Window s (pos s l.w l.a) b z.1 ∧ VectorAt s l.w z.1 (recover h B (A i) k 0 0) ∧
      z.2 ≤ rowFee m k l := by
  obtain ⟨hu,hv,hc⟩ := zero_spec hw hb
  obtain ⟨hz,hv',hd⟩ := walk_spec hw hs (hb.trans_eq hu.size.symm) (hp.keep hs hu)
    hv (r := 0) (k := k) (by omega) i
  exact ⟨hu.trans hz,hv',Nat.add_le_add hc hd⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
