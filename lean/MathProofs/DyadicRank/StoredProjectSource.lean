import MathProofs.DyadicRank.StoredProjectDot
import MathProofs.DyadicRank.StoredKeepKeys

/-! During interpolation both key files and the transcript precede
the writable rows. The saved image is used only in the proof. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)

variable {q x n m base w s t : ℕ} {l : Frame} {h : Store} {b u : Bank}
  {A : Matrix (Fin x) (Fin n) (ZMod q)} {B : Matrix (Fin l.a) (Fin n) (ZMod q)}

def Sources (base m : ℕ) (l : Frame) (h : Store) (b : Bank)
    (A : Matrix (Fin x) (Fin n) (ZMod q)) (B : Matrix (Fin l.a) (Fin n) (ZMod q)) :=
  ∀ d z, Window (limit l) d b z →
    Matches base l.w m z A ∧ Matches l.base l.w l.m z B ∧
    ∀ k < l.a*(l.a+1), peek l z (.record k) = h (.record k)

theorem Sources.keep (hp : Sources base m l h b A B)
    (hs : limit l ≤ s) (hw : Window s t b u) : Sources base m l h u A B := by
  intro d z hz
  exact hp (max t d) z ((hw.widen hs (le_max_left ..)).trans (hz.widen le_rfl (le_max_right ..)))

theorem read_end {i : Site} (hi : Fits l.a l.m i) :
    start l i + l.w ≤ limit l := by
  unfold start limit
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (word_lt hi)) _

theorem supply {N : Rows} {j : Shore} {xs ys : List ℕ} [Fact q.Prime]
    (ho : Lookup.Packed base w b (orderedKeys (keys N j xs)))
    (hd : ys.Nodup) (hn : simple N ys) (hw : q ≤ 2^w)
    (hb : Input N j ys (base + w*(keys N j xs).length) w b) (n : ℕ) :
    let l := layout N j ys (base + w*(keys N j xs).length) w
    let z := run q l b
    Sources base (keys N j xs).length l (peek l z.bank) z.bank
      (panel (ZMod q) n N j xs) (panel (ZMod q) n N j ys) := by
  intro l z d u hu
  have hr : Window l.base (limit l) b z.bank := (run_spec hd hn hw hb).2.2.2.2.2
  have hl : l.base ≤ limit l := Nat.le_add_right ..
  have hx := ho.keep hr (.inl (by rw [orderedKeys,List.length_mergeSort]; exact le_rfl))
  have hy := kept_keys hd hn hw hb
  have hx' := hx.keep hu (.inl (by rw [orderedKeys,List.length_mergeSort]; exact hl))
  have hy' := hy.keep hu (.inl (by
    rw [orderedKeys,List.length_mergeSort]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w
      (show l.m ≤ total l.a l.m by unfold total; omega)) l.base))
  refine ⟨Lookup.entry q hx',Lookup.entry q hy',fun k hk => ?_⟩
  exact congrArg Fin.val (hu.read (.inl (read_end (i := .record k) (l := l) hk)))

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
