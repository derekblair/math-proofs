import MathProofs.DyadicRank.StoredLayerSupply

/-! A table pass returns both the end of the answer vector and
the first free slot of the next layer. It can leave an arbitrary
suffix to the surrounding net. Its bank charge is additional to
the actual instruction writer. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout weight flatten table)
open StoredSink (State drain)
open StoredNumber (Reg)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Tape (Formula Code)
variable {I O : Type} [Layout I] [Layout O] {n p k s t j : ℕ} {m : Bank}

def run (A j s : ℕ) (f : I → Reg n p k) (xs : List (Formula I))
    (m : Bank) (hm : top j n p k (Layout.width (X := I)) ≤ m.size) (x : State t) :=
  let z := install j (ordered f) m
  let g := source (install_spec (ordered f) hm).2.1
  let y := scan A g (stream xs) (cursor k s,x)
  let b := advance k s (weight xs)
  (z.1,y.2,y.1.val,b.1,z.2+overhead j n p k (Layout.width (X := I)) xs)

set_option maxHeartbeats 1000000 in
theorem table_spec (A : ℕ) (f : I → Reg n p k) (a : O → Formula I)
    (hm : top j n p k (Layout.width (X := I)) ≤ m.size)
    (hs : s+(table a).cost ≤ k+1) (x : State t) (u : Code (Reg n p k)) :
    let d := Layout.width (X := I)
    let z := run A j s f (flatten a) m hm x
    Window j (top j n p k d) m z.1 ∧
      drain A ((table a).emit k s f u) x = drain A u z.2.1 ∧
      z.2.2.1 = s+Layout.width (X := O) ∧ z.2.2.2.1 = s+(table a).cost ∧
      z.2.2.2.2 ≤ bound j n p k d (table a).cost := by
  change s+weight (flatten a) ≤ k+1 at hs
  have hl : s+(flatten a).length ≤ k+1 :=
    (Nat.add_le_add_left (StoredNet.length_le _) _).trans hs
  have ho : (flatten a).length = Layout.width (X := O) := by rw [flatten,List.length_ofFn]
  obtain ⟨hw,_,hc⟩ := install_spec (ordered f) hm
  dsimp only [run]
  simp only [source_eq,scan_rows A f _ x hs,cursor_val hl,advance_eq hs,hc]
  rw [ho]
  exact ⟨hw,StoredSink.rows_eq A f (flatten a) s u x,rfl,rfl,overhead_le _ _ _ _ _ _⟩

end DyadicRank.StoredLayer
