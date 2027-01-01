import MathProofs.DyadicRank.StoredProjectSource

/-! A scalar correction needs one read of the old coefficient and
one normal entry. The scalar is computed before any store. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)

def normal (l : Frame) (h : Store) (q r : ℕ) : Fin l.a → ZMod q :=
  fun i => h (.record (r*(l.a+1)+1+i.val))

def adjust (q s r d : ℕ) (l : Frame) (i : ℕ) (b : Bank) :=
  let y := fetch l.w (pos s l.w i) b
  let u := fetch l.w (start l (.record (r*(l.a+1)+1+i))) b
  ((y.1.val + d * (u.1.val % q) % q) % q,y.2+u.2)

variable {q x n m base s r : ℕ} [Fact q.Prime] {l : Frame} {h : Store} {b : Bank}
  {A : Matrix (Fin x) (Fin n) (ZMod q)} {B : Matrix (Fin l.a) (Fin n) (ZMod q)}
  {c : Fin l.a → ZMod q}

theorem adjust_spec (hw : q ≤ 2^l.w) (hs : limit l ≤ s) (hb : pos s l.w l.a ≤ b.size)
    (hp : Sources base m l h b A B) (hv : VectorAt s l.w b c) (hr : r < l.a) (d : ZMod q) :
    let z := paintRow s l.w (adjust q s r d.val l) l.a b
    Window s (pos s l.w l.a) b z.1 ∧
      VectorAt s l.w z.1 (fun i => c i + d * normal l h q r i) ∧
      z.2 ≤ l.a*(l.w+l.w+l.w) := by
  refine paint_spec (fee := l.w+l.w) hw hb _ ?_
  intro i u hu
  have hy : (fetch l.w (pos s l.w i.val) u).1.val = (c i).val :=
    (congrArg Fin.val (hu.read (.inr le_rfl))).trans (hv i)
  have hk : r*(l.a+1)+1+i.val < l.a*(l.a+1) := by
    have hz := Nat.mul_le_mul_right (l.a+1) hr
    rw [Nat.succ_mul] at hz
    omega
  have he := (hp _ u (hu.widen hs le_rfl)).2.2 _ hk
  unfold peek at he
  simp only [adjust,hy,he,fetch_probes,normal,ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,
    le_refl,and_self]

def updateRow (q x m base s i r j : ℕ) (l : Frame) (b : Bank) :=
  let v := Lookup.query base l.w m (j*x+i) b
  let y := sumWords q (term q s j l b) l.a
  let d := (v.1 + q - y.1) % q
  let z := paintRow s l.w (adjust q s r d l) l.a b
  (z.1,v.2 + y.2 + z.2)

def updateFee (m : ℕ) (l : Frame) :=
  lookupFee l.w m + l.a*(l.w+lookupFee l.w l.m) + l.a*(l.w+l.w+l.w)

theorem update_spec (hw : q ≤ 2^l.w) (hs : limit l ≤ s) (hb : pos s l.w l.a ≤ b.size)
    (hp : Sources base m l h b A B) (hv : VectorAt s l.w b c) (hr : r < l.a)
    (i : Fin x) (j : Fin n) :
    let z := updateRow q x m base s i.val r j.val l b
    Window s (pos s l.w l.a) b z.1 ∧
      VectorAt s l.w z.1 (StoredPivot.correct B (A i) c j (normal l h q r)) ∧
      z.2 ≤ updateFee m l := by
  obtain ⟨hx,hy,_⟩ := hp _ b (Window.refl _ (limit l) b)
  obtain ⟨he,hf⟩ := dot_spec hv hy j
  obtain ⟨hz,hv',hg⟩ := adjust_spec hw hs hb hp hv hr (A i j - StoredPivot.value B c j)
  simp only [updateRow,hx i j,he,difference]
  exact ⟨hz,hv',Nat.add_le_add (Nat.add_le_add (Lookup.probes ..) hf) hg⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
