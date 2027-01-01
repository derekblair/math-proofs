import MathProofs.DyadicRank.StoredPoolIndex

/-! Follow the names produced by the two child calls. The copy
includes the header, even for a row with no targets. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)
open Lookup (Packed)

def gatherRows (dir w : ℕ) : ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, b => (b,0)
  | a+1, names, dst, b =>
    let x := fetch w names b
    let p := fetch w (dir+w*x.1.val) b
    let h := fetch w p.1.val b
    let k := h.1.val+1
    let u := Sort.combine w p.1.val p.1.val dst k 0 b
    let v := gatherRows dir w a (names+w) (dst+w*k) u.1
    (v.1,x.2+p.2+h.2+u.2+v.2)

def gatherFee (w a v : ℕ) := w*(6*a+3*v)

variable {N : Rows} {xs : List ℕ} {dir w cut names dst : ℕ} {b : Bank}

set_option maxHeartbeats 700000 in
theorem gather_spec (hi : Index N xs dir w cut b) (hn : Packed names w b xs)
    (he : names+w*xs.length ≤ dst) (hl : cut ≤ dst)
    (hr : dst+w*(Emit.serial N xs).length ≤ b.size) :
    let z := gatherRows dir w xs.length names dst b
    Window dst (dst+w*(Emit.serial N xs).length) b z.1 ∧
      Packed dst w z.1 (Emit.serial N xs) ∧ z.2 ≤ gatherFee w xs.length (volume N xs) := by
  induction xs generalizing names dst b with
  | nil => exact ⟨Window.refl ..,by simp [Emit.serial,Packed],Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨hx,hn'⟩ := Emit.packed_cons.mp hn
    have hp := hi.rows x List.mem_cons_self
    have hh := (Emit.packed_cons.mp hp).1
    have hs := (hi.ends x List.mem_cons_self).trans (hi.le.trans hl)
    rw [List.length_cons,Nat.mul_succ] at he
    rw [blocked,List.length_append,Nat.mul_add] at hr
    have hu : dst+w*(block N x).length ≤ b.size := by omega
    obtain ⟨wu,pu,cu⟩ := Sort.copy_spec hp hu (.inl hs)
    have hi' := (hi.keep wu hl).restrict (List.subset_cons_of_subset x (List.Subset.refl xs))
    obtain ⟨wv,pv,cv⟩ := ih hi' (hn'.keep wu (.inl (by omega)))
      (dst := dst+w*(block N x).length) (by omega) (by omega) (by rw [wu.size]; omega)
    have hv : volume N (x :: xs) = (N x).length + volume N xs := by simp [volume]
    rw [blocked,List.length_append,Nat.mul_add,← Nat.add_assoc dst]
    change (fetch w (fetch w (dir+w*x) b).1.val b).1.val = (N x).length at hh
    simp only [List.length_cons,gatherRows,hx,hh,fetch_probes]
    refine ⟨(wu.widen le_rfl (Nat.le_add_right ..)).trans
      (wv.widen (Nat.le_add_right ..) le_rfl),
      Emit.packed_append.mpr ⟨pu.keep wv (.inl le_rfl),pv⟩,?_⟩
    refine (Nat.add_le_add (Nat.add_le_add_left cu _) cv).trans_eq ?_
    rw [hv,block,List.length_cons]
    unfold gatherFee
    ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
