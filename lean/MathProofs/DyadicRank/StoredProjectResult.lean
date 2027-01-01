import MathProofs.DyadicRank.StoredProjectTable

/-! One call to the selector on the merge basis, then one sweep
over the original rows. The returned bank contains the left factor
and retains the support file of the right factor. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)

def solve (q n x m base : ℕ) (l : Frame) (b : Bank) :=
  let z := run q l b
  let u := fill q n x m base z.val l x z.bank
  (u.1,z.probes+u.2)

def cost (x m : ℕ) (l : Frame) := l.w*meter l.a l.m + x*rowFee m l.a l

variable {q n w base : ℕ} [Fact q.Prime] {N : Rows} {t : Shore} {xs ys : List ℕ} {b : Bank}

def frame (N : Rows) (t : Shore) (xs ys : List ℕ) (base w : ℕ) :=
  layout N t ys (base + w*(keys N t xs).length) w

theorem solve_spec (ho : Lookup.Packed base w b (orderedKeys (keys N t xs)))
    (hd : ys.Nodup) (hn : simple N ys) (hw : q ≤ 2^w)
    (hb : Input N t ys (base + w*(keys N t xs).length) w b)
    (hr : line (frame N t xs ys base w) xs.length ≤ b.size)
    (hk : (run q (frame N t xs ys base w) b).val = ys.length) (n : ℕ) :
    let l := frame N t xs ys base w
    let m := (keys N t xs).length
    let z := solve q n xs.length m base l b
    Window l.base (line l xs.length) b z.1 ∧
      Lookup.Packed l.base w z.1 (orderedKeys (keys N t ys)) ∧
      decode q xs.length l z.1 = coefficients q n N t xs ys l.base w b ∧
      z.2 ≤ cost xs.length m l := by
  intro l m z
  obtain ⟨_,_,_,_,hc,hu⟩ := run_spec hd hn hw hb
  have hp := supply ho hd hn hw hb n
  obtain ⟨hz,he,hf⟩ := table_spec hw (hr.trans_eq hu.size.symm) hp hk.le
  have hle : l.base ≤ limit l := Nat.le_add_right ..
  have hhi : limit l ≤ line l xs.length := Nat.le_add_right ..
  have hm : l.base + w*(orderedKeys (keys N t ys)).length ≤ limit l := by
    rw [orderedKeys,List.length_mergeSort]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w
      (show l.m ≤ total l.a l.m by unfold total; omega)) _
  have hf' := hf.trans_eq (congrArg (fun k => xs.length * rowFee m k l) hk)
  exact ⟨(hu.widen le_rfl hhi).trans (hz.widen hle le_rfl),
    (kept_keys hd hn hw hb).keep hz (.inl hm),he,Nat.add_le_add hc hf'⟩

theorem factor_bank (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (d : ℕ)
    (hw : q ≤ 2^w) (ho : Lookup.Packed base w b (orderedKeys (keys N t xs)))
    (hb : Input N t (merge N (pick q) t d xs).chosen (base + w*(keys N t xs).length) w b)
    (hr : line (frame N t xs (merge N (pick q) t d xs).chosen base w) xs.length ≤ b.size) :
    let ys := (merge N (pick q) t d xs).chosen
    let A := panel (ZMod q) n N t xs
    let l := frame N t xs ys base w
    let B : Matrix (Fin l.a) (Fin n) (ZMod q) := panel (ZMod q) n N t ys
    let m := (keys N t xs).length
    let z := solve q n xs.length m base l b
    l.a = A.rank ∧ decode q xs.length l z.1 * B = A ∧
      Matches l.base w l.m z.1 B ∧ Window l.base (line l xs.length) b z.1 ∧
      z.2 ≤ cost xs.length m l := by
  intro ys A l B m z
  have hy : Basis (ZMod q) n N t xs ys := (merge_rank (q := q) hd hn ht d).1
  have hs : simple N ys := fun x hx => hn x (hy.subset hx)
  obtain ⟨hv,he⟩ := packed_factor hd hn ht d hw hb
  obtain ⟨hz,hp,hu,hc⟩ := solve_spec ho hy.distinct hs hw hb hr (hv.trans hy.size.symm) n
  exact ⟨hy.size,(congrArg (fun C : Matrix (Fin xs.length) (Fin l.a) (ZMod q) => C * B) hu).trans he,Lookup.entry q hp,hz,hc⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
