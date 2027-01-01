import MathProofs.DyadicRank.StoredStackFrame
import MathProofs.DyadicRank.StoredIndexStart

/-! Compare frame traffic with the new heap traffic, independently of
the input keys. Each reassembled parent pays for one push and pop. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Heap parent tick emit)
open StoredStack (capacity step)
open StoredTrie (buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window put_probes)

theorem emit_fee (A x y b : ℕ) (s : Heap) :
    (emit A x y b s).fee = s.fee+buildRate A := by
  simp only [emit,StoredTrie.place,StoredTrie.push,put_probes,StoredIndex.increment_cost]
  rfl

theorem parent_fee (A x y c : ℕ) (s : Heap) :
    2*s.fee+step A ≤ 2*(parent A x y c s).2.fee := by
  dsimp only [parent,tick]
  rw [emit_fee,step]
  omega

theorem insert_fee (A x y d j p : ℕ) (s : Heap) :
    2*s.fee+d*step A ≤ 2*(StoredPath.insert A x y d j p s).2.fee := by
  induction d generalizing j p with
  | zero =>
    simp only [StoredPath.insert,emit_fee,Nat.zero_mul]
    omega
  | succ d ih =>
    rw [StoredPath.insert,Nat.succ_mul d,← Nat.add_assoc]
    split <;> exact (Nat.add_le_add_right (ih _ _) _).trans (parent_fee _ _ _ _ _)

structure Scratch where
  mem : Bank
  cost : ℕ

structure Covered (A d : ℕ) (s t : Heap) (a b : Scratch) : Prop where
  edit : Window 1 (capacity A d) a.mem b.mem
  fee : b.cost+2*s.fee ≤ a.cost+2*t.fee

variable {A d : ℕ} {s t u : Heap} {a b c : Scratch}

theorem Covered.refl (A d : ℕ) (s : Heap) (a : Scratch) :
    Covered A d s s a a := ⟨Window.refl _ _ _,le_rfl⟩

theorem Covered.trans (h : Covered A d s t a b) (g : Covered A d t u b c) :
    Covered A d s u a c := by
  refine ⟨h.edit.trans g.edit,?_⟩
  have hh := h.fee
  have hg := g.fee
  omega

theorem Covered.widen (h : Covered A d s t a b) {v : Heap}
    (hs : v.fee ≤ s.fee) (ht : t.fee ≤ u.fee) : Covered A d v u a b := by
  refine ⟨h.edit,?_⟩
  have hh := h.fee
  omega

def Fits (A d : ℕ) (a : Scratch) := capacity A d ≤ a.mem.size ∧ capacity A d < 2^A

theorem Covered.next (h : Covered A d s t a b) (hf : Fits A d a) : Fits A d b :=
  ⟨hf.1.trans_eq h.edit.size.symm,hf.2⟩

end DyadicRank.StoredThread
