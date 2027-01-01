import MathProofs.DyadicRank.StoredBitView

/-! The forward pass reads two packed operands, writes a contiguous
record and threads the cursor and link through its return value. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q w : ℕ} {t : Code (ZMod q)} {b : Bank}

def fields (u : Cmd (ZMod q)) (p : ℕ) (v : ℕ → ZMod q) : List ℕ :=
  match u with
  | .leaf _ z => [z.val, 0]
  | .gate a => [p, a.x, a.y, tag a.coeff, (Heap.result a v).val, 0]

def field (q w : ℕ) (b : Bank) (i : ℕ) : ZMod q := get w b i

structure State where
  bank : Bank
  next : ℕ
  link : ℕ
  count : ℕ

def issue (w : ℕ) (u : Cmd (ZMod q)) (s : State) : State :=
  let xs := fields u s.link (field q w s.bank)
  let d := dst u s.next
  let a := write w xs (start u s.next) s.bank
  match u with
  | .leaf _ _ => ⟨a, d + 2, s.link, s.count⟩
  | .gate _ => ⟨a, d + 2, d, s.count + 1⟩

def fill (w : ℕ) (b : Bank) : Code (ZMod q) → State
  | [] => ⟨b, 1, 0, 0⟩
  | u :: us => issue w u (fill w b us)

theorem fields_length (u : Cmd (ZMod q)) (v : ℕ → ZMod q) (p c : ℕ) :
    start u c + (fields u p v).length = dst u c + 2 := by
  cases u <;> rfl

theorem fields_eq {u : Cmd (ZMod q)} (h : legal (u :: t))
    (hv : View w b (values t) (fun _ => 0) t) [NeZero q] :
    fields u (top t) (field q w b) = fields u (top t) (values t) := by
  cases u with
  | leaf => rfl
  | gate a =>
    rw [legal] at h
    simp only [fields, Heap.result, field, (hv.read h.2.1).1, (hv.read h.2.2).1,
      ZMod.natCast_zmod_val]

theorem fields_fit {u : Cmd (ZMod q)} (h : legal (u :: t)) [NeZero q]
    (hq : q < 2 ^ w) (hc : cursor t < 2 ^ w) :
    ∀ z ∈ fields u (top t) (values t), z < 2 ^ w := by
  have hv (z : ZMod q) := (ZMod.val_lt z).trans hq
  have hz : 0 < 2 ^ w := by positivity
  cases u with
  | leaf g z => simp [fields, hv, hz]
  | gate a =>
    rw [legal] at h
    have ht : tag a.coeff < 2 ^ w := by
      cases a.coeff with
      | none => exact hq
      | some z => exact hv z
    have hx := bounds h.2.1
    have hy := bounds h.2.2
    simp only [fields, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨(top_lt t).trans hc, by omega, by omega, ht, hv _, hz⟩

theorem place {u : Cmd (ZMod q)} [NeZero q]
    (hb : holds w b (fields u (top t) (values t)) (start u (cursor t)))
    (h : View w b (values (u :: t)) (fun _ => 0) t) :
    View w b (values (u :: t)) (fun _ => 0) (u :: t) := by
  rw [View]
  refine ⟨h, ?_⟩
  cases u with
  | leaf g z =>
    simp only [start, fields, holds] at hb
    simp only [header, values, Function.update_self, dst, eval, ZMod.val_zero]
    exact ⟨trivial, hb.1, hb.2.1⟩
  | gate a =>
    simp only [start, fields, holds] at hb
    simp only [header, values, Function.update_self, dst, eval, ZMod.val_zero]
    exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩

end DyadicRank.StoredBit.Stream
