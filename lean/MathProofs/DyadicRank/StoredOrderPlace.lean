import MathProofs.DyadicRank.StoredOrderCollect

/-! Names are relocated after sorting. The beginning of the spare
buffer now belongs to the selector and can be overwritten. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def place (t : Shore) (a src names dst w : ℕ) (b : Bank) : Emit.Sent :=
  let u := collect t a src dst w b
  let v := combine w names names (dst+w*u.count) a 0 u.bank
  ⟨u.count,v.1,u.probes+v.2⟩

def high (l : Frame) := max (endSort l.base l.w l.m) (limit l)

theorem pool_end (l : Frame) : l.base + l.w*l.m + l.w*l.a ≤ limit l := by
  rw [Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left l.w
    (show l.m+l.a ≤ total l.a l.m by unfold total; omega)) _

variable {N : Rows} {t : Shore} {xs : List ℕ} {src dst names w : ℕ} {b : Bank}

theorem place_spec (hw : t.2*xs.length ≤ 2^w) (hp : Packed src w b (Emit.serial N xs))
    (hx : Packed names w b xs) (hd : src+w*(Emit.serial N xs).length ≤ dst)
    (hn : names+w*xs.length ≤ dst) (hr : high (layout N t xs dst w) ≤ b.size) :
    let ks := keys N t xs
    let z := place t xs.length src names dst w b
    z.count = ks.length ∧ Input N t xs dst w z.bank ∧
      Window dst (high (layout N t xs dst w)) b z.bank ∧
      z.probes ≤ fee w xs.length (volume N xs) ks.length + xs.length*(3*w) := by
  let l := layout N t xs dst w
  have h₁ : endSort dst w (keys N t xs).length ≤ high l := le_max_left ..
  have h₂ : limit l ≤ high l := le_max_right ..
  obtain ⟨he,hk,hu,hc⟩ := collect_spec hw hp hd (h₁.trans hr)
  have hle : dst ≤ dst+w*(keys N t xs).length := Nat.le_add_right ..
  have hhi : dst+w*(keys N t xs).length+w*xs.length ≤ high l := (pool_end l).trans h₂
  obtain ⟨hv,hy,hf⟩ := copy_spec (hx.keep hu (.inl hn))
    (hhi.trans (hr.trans_eq hu.size.symm)) (.inl (hn.trans hle))
  have hk' := hk.keep hv (.inl (by rw [orderedKeys,List.length_mergeSort]))
  have hz := (hu.widen le_rfl h₁).trans (hv.widen hle hhi)
  simp only [place,he]
  exact ⟨trivial,loaded hk' hy (h₂.trans (hr.trans_eq hz.size.symm)),hz,Nat.add_le_add hc hf⟩

def select (q : ℕ) (t : Shore) (a src names dst w : ℕ) (b : Bank) :=
  let z := place t a src names dst w b
  let u := run q ⟨a,z.count,dst,w⟩ z.bank
  (z.count,u.val,u.bank,z.probes+u.probes)

theorem select_spec {n q : ℕ} [Fact q.Prime] (hd : xs.Nodup) (hn : simple N xs)
    (ht : t.2 ≤ n) (hq : q ≤ 2^w) (hw : t.2*xs.length ≤ 2^w)
    (hp : Packed src w b (Emit.serial N xs)) (hx : Packed names w b xs)
    (hs : src+w*(Emit.serial N xs).length ≤ dst) (hi : names+w*xs.length ≤ dst)
    (hr : high (layout N t xs dst w) ≤ b.size) :
    let l := layout N t xs dst w
    let z := select q t xs.length src names dst w b
    z.1 = l.m ∧ Window dst (high l) b z.2.2.1 ∧
      z.2.2.2 ≤ fee w l.a (volume N xs) l.m + l.a*(3*w) + w*meter l.a l.m ∧
      ∃ ys, Basis (ZMod q) n N t xs ys ∧ z.2.1 = ys.length ∧
        Output xs.length (peek l z.2.2.1) 0 ys (batch q N t xs).tape := by
  obtain ⟨he,hb,hu,hc⟩ := place_spec hw hp hx hs hi hr
  obtain ⟨_,_,_,_,hf,hv⟩ := run_spec hd hn hq hb
  simp only [select,he]
  exact ⟨rfl,hu.trans (hv.widen le_rfl (le_max_right ..)),Nat.add_le_add hc hf,
    basis hd hn ht hq hb⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
