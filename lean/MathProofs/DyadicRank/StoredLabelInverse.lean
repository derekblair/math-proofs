import MathProofs.DyadicRank.StoredPoolBuild
import MathProofs.DyadicRank.StoredFastLoopOrder

/-! Read the vertex permutation once. Scatter each position under
its old identifier. No initial value is required in the inverse table. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put fetch_probes put_probes)
open Lookup (Packed)
open Pool (ptr)

open Arena (narrow)

def scatter (tab w : ℕ) : ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, b => (b,0)
  | a+1, i, src, b =>
    let x := fetch w src b
    let u := scatter tab w a (i+1) (src+w) b
    let v := put w (tab+w*x.1.val) (narrow w i) u.1
    (v.1,x.2+u.2+v.2)

variable {n tab w src i : ℕ} {xs : List (Fin n)} {b : Bank}

theorem inside (tab w : ℕ) (x : Fin n) : tab+w*x.val+w ≤ tab+w*n := by
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ x.isLt) _

theorem scatter_spec (hd : xs.Nodup) (hp : Packed src w b (pos xs))
    (hf : i+xs.length ≤ 2^w) (hr : tab+w*n ≤ b.size) :
    let z := scatter tab w xs.length i src b
    Window tab (tab+w*n) b z.1 ∧
      (∀ x ∈ xs, ptr tab w x.val z.1 = i+xs.idxOf x) ∧ z.2 = xs.length*(2*w) := by
  induction xs generalizing src i with
  | nil => exact ⟨Window.refl ..,by simp,(Nat.zero_mul _).symm⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨he,hp'⟩ := Emit.packed_cons.mp (show Packed src w b (x.val :: pos xs) from hp)
    rw [List.length_cons] at hf
    obtain ⟨hu,pu,cu⟩ := ih ht hp' (i := i+1) (by omega)
    obtain ⟨hv,pv,hk⟩ := Pool.scatter_cell (src := i) (inside tab w x)
      (hr.trans_eq hu.size.symm) (by omega)
    simp only [List.length_cons,scatter,he,fetch_probes,put_probes]
    refine ⟨hu.trans hv,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simpa only [List.idxOf_cons_self,Nat.add_zero] using pv
      · have hne : x ≠ y := fun h => hx (h ▸ hy)
        rw [hk _ (fun h => hne (Fin.ext h.symm)),pu y hy,List.idxOf_cons_ne _ hne]
        omega
    · rw [cu,Nat.succ_mul xs.length]
      omega

def Table (o : Order (Fin n)) (tab w : ℕ) (b : Bank) :=
  ∀ x : Fin n, ptr tab w x.val b = o.vertices.idxOf x

theorem Table.keep {o : Order (Fin n)} {c : Bank} {lo hi : ℕ}
    (ht : Table o tab w b) (e : Window lo hi b c) (hl : tab+w*n ≤ lo) :
    Table o tab w c := by
  intro x
  exact (congrArg Fin.val (e.read (k := tab+w*x.val) (w := w) (.inl
    ((inside tab w x).trans hl)))).trans (ht x)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
