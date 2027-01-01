import MathProofs.DyadicRank.StoredProjectReplay

/-! Coefficients are computed in their final locations. A later
row may see earlier results in the bank, but cannot change them. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch)

def line (l : Frame) := pos (limit l) (l.w*l.a)

theorem line_succ (l : Frame) (i : ℕ) : line l (i+1) = pos (line l i) l.w l.a :=
  pos_succ ..

theorem line_le (l : Frame) {i j : ℕ} (h : i ≤ j) : line l i ≤ line l j := mono _ _ h

def fill (q n x m base k : ℕ) (l : Frame) : ℕ → Bank → Bank × ℕ
  | 0, b => (b,0)
  | i+1, b =>
    let z := fill q n x m base k l i b
    let u := makeRow q n x m base (line l i) i k l z.1
    (u.1,z.2+u.2)

def decode (q x : ℕ) (l : Frame) (b : Bank) : Matrix (Fin x) (Fin l.a) (ZMod q) :=
  Matrix.of fun i j => ((fetch l.w (pos (line l i.val) l.w j.val) b).1.val : ZMod q)

variable {q x n m base k : ℕ} [Fact q.Prime] {l : Frame} {h : Store} {b : Bank}
  {A : Matrix (Fin x) (Fin n) (ZMod q)} {B : Matrix (Fin l.a) (Fin n) (ZMod q)}

theorem fill_spec (hw : q ≤ 2^l.w) (hb : line l x ≤ b.size)
    (hp : Sources base m l h b A B) (hk : k ≤ l.a) (d : ℕ) (hd : d ≤ x) :
    let z := fill q n x m base k l d b
    Window (limit l) (line l d) b z.1 ∧
      (∀ i : Fin x, i.val < d → VectorAt (line l i.val) l.w z.1 (recover h B (A i) k 0 0)) ∧
      z.2 ≤ d * rowFee m k l := by
  induction d with
  | zero => exact ⟨Window.refl ..,fun _ e => by omega,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨hz,he,hc⟩ := ih (by omega)
    have hs : limit l ≤ line l d := Nat.le_add_right ..
    have hr := (line_le l hd).trans (hb.trans_eq hz.size.symm)
    rw [line_succ] at hr
    obtain ⟨hu,hv,hf⟩ := row_spec hw hs hr (hp.keep le_rfl hz) hk ⟨d,hd⟩
    rw [fill,line_succ,Nat.succ_mul]
    refine ⟨(hz.widen le_rfl (Nat.le_add_right ..)).trans (hu.widen hs le_rfl),
      ?_,Nat.add_le_add hc hf⟩
    intro i hi
    by_cases h : i.val = d
    · rw [show i = (⟨d,hd⟩ : Fin x) from Fin.ext h]
      exact hv
    have hlt : i.val < d := by omega
    intro j
    have hsep : pos (line l i.val) l.w j.val + l.w ≤ line l d := by
      rw [← pos_succ]
      exact (mono _ _ j.isLt).trans ((line_succ l i.val).symm.trans_le (line_le _ hlt))
    exact (congrArg Fin.val (hu.read (.inl hsep))).trans (he i hlt j)

theorem table_spec (hw : q ≤ 2^l.w) (hb : line l x ≤ b.size)
    (hp : Sources base m l h b A B) (hk : k ≤ l.a) :
    let z := fill q n x m base k l x b
    Window (limit l) (line l x) b z.1 ∧
      decode q x l z.1 = Matrix.of (fun i => recover h B (A i) k 0 0) ∧
      z.2 ≤ x * rowFee m k l := by
  obtain ⟨hz,he,hc⟩ := fill_spec hw hb hp hk x le_rfl
  refine ⟨hz,?_,hc⟩
  ext i j
  rw [decode,Matrix.of_apply,Matrix.of_apply,he i i.isLt j,ZMod.natCast_zmod_val]

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
