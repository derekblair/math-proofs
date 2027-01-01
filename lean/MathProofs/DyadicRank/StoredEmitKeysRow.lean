import MathProofs.DyadicRank.StoredEmitKeysFile

/-! The row loop advances the input on a miss. On a hit it also
advances the output, placing one encoded key at the old cursor. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec fetch_probes put_probes)
open Arena (narrow narrow_ok)
open Lookup (Packed)

def visit (t : Shore) (a i src dst w : ℕ) (b : Bank) : Sent :=
  let z := fetch w src b
  let j := z.1.val
  if t.1 ≤ j ∧ j < t.2 then
    let r := put w dst (narrow w (j*a+i)) b
    ⟨1,r.1,z.2+r.2⟩
  else ⟨0,b,z.2⟩

def rowLoop (t : Shore) (a i w : ℕ) : ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, b => ⟨0,b,0⟩
  | m+1, src, dst, b =>
    let u := visit t a i src dst w b
    combine u (rowLoop t a i w m (src+w) (dst+w*u.count) u.bank)

def chunk (t : Shore) (a i j : ℕ) : List ℕ :=
  if t.1 ≤ j ∧ j < t.2 then [j*a+i] else []

def payload (t : Shore) (a i : ℕ) (js : List ℕ) :=
  (js.filter fun j => decide (t.1 ≤ j ∧ j < t.2)).map fun j => j*a+i

theorem payload_cons (t : Shore) (a i j : ℕ) (js : List ℕ) :
    payload t a i (j :: js) = chunk t a i j ++ payload t a i js := by
  by_cases h : t.1 ≤ j ∧ j < t.2 <;> simp [payload,List.filter_cons,chunk,h]

variable {t : Shore} {a i j src dst w : ℕ} {b : Bank}

theorem visit_spec (hw : t.2*a ≤ 2^w) (hi : i < a)
    (he : (fetch w src b).1.val = j) (hr : dst+w*(chunk t a i j).length ≤ b.size) :
    Produced dst w b 1 (chunk t a i j) (visit t a i src dst w b) := by
  by_cases h : t.1 ≤ j ∧ j < t.2
  · have hk : j*a+i < 2^w := by
      have hu := (Nat.mul_le_mul_right a h.2).trans hw
      rw [Nat.succ_mul] at hu
      omega
    simp only [chunk,ite_eq_left h,List.length_singleton,Nat.mul_one] at hr
    obtain ⟨hu,hv⟩ := store_spec (narrow w (j*a+i)) hr
    simp only [visit,he,fetch_probes,ite_eq_left h,chunk]
    refine ⟨rfl,packed_cons.mpr ⟨(congrArg Fin.val hv).trans (narrow_ok _ _ hk),?_⟩,?_,?_⟩
    · simp [Packed]
    · rw [List.length_singleton,Nat.mul_one]
      exact hu
    · simp only [put_probes,List.length_singleton,Nat.mul_add,Nat.mul_one]
  · simp only [visit,he,fetch_probes,ite_eq_right h,chunk]
    exact ⟨rfl,by simp [Packed],Window.refl ..,by simp⟩

theorem row_spec {js : List ℕ} (hw : t.2*a ≤ 2^w) (hi : i < a)
    (hp : Packed src w b js) (hd : src+w*js.length ≤ dst)
    (hr : dst+w*(payload t a i js).length ≤ b.size) :
    Produced dst w b js.length (payload t a i js) (rowLoop t a i w js.length src dst b) := by
  induction js generalizing src dst b with
  | nil => exact empty ..
  | cons j js ih =>
    obtain ⟨he,hp'⟩ := packed_cons.mp hp
    rw [List.length_cons,Nat.mul_succ] at hd
    rw [payload_cons,List.length_append,Nat.mul_add] at hr
    have hu := visit_spec hw hi he (dst := dst) (by omega)
    have hnext := hp'.keep hu.window (Or.inl (by omega))
    rw [List.length_cons,rowLoop,payload_cons,Nat.add_comm js.length 1]
    refine hu.join (ih hnext (by omega) ?_)
    rw [hu.window.size,hu.count]
    omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit
