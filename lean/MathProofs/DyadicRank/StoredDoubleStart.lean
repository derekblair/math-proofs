import MathProofs.DyadicRank.StoredDoubleFile
import MathProofs.DyadicRank.StoredDoubleOrder

/-! Construct the doubled adjacency lists and permutation in a
fresh interval of the same bank. On return both inputs remain live. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Emit (serial)
open Lookup (Packed)
open Label (source)
open StoredPad (hostList)

def build (n a src perm dst ord w : ℕ) (b : Bank) :=
  let u := file n a src dst w b
  let v := twin n w n perm ord (ord+w*n) u.bank
  (v.1,u.probes+v.2)

structure Input {n : ℕ} (G : Route.Input n) (o : Order (Fin n)) (src perm dst ord w : ℕ)
    (b : Bank) : Prop where
  rows : Packed src w b (serial (source G) (List.range n))
  order : Packed perm w b (pos o.vertices)
  wide : n+n ≤ 2^w
  headers : ∀ x, (G x).length+1 < 2^w
  rowsEnd : src+w*(n+Arena.entries G) ≤ dst
  permEnd : perm+w*n ≤ dst
  next : dst+w*(n+n+(Arena.entries G+2*n)) ≤ ord
  room : ord+w*(n+n) ≤ b.size

variable {n src perm dst ord w : ℕ} {G : Route.Input n} {o : Order (Fin n)} {b : Bank}

theorem build_spec (h : Input G o src perm dst ord w b) (a : Fin n) :
    let z := build n a.val src perm dst ord w b
    Window dst (ord+w*(n+n)) b z.1 ∧
      Packed dst w z.1 (serial (source (hostList G a)) (List.range (n+n))) ∧
      Packed ord w z.1 (pos (StoredPad.order o).vertices) ∧
      z.2 = w*(8*n+2*Arena.entries G) := by
  have he : dst+w*(serial (source (hostList G a)) (List.range (n+n))).length ≤ ord := by
    rw [source_size,entries G a o]; exact h.next
  have hd : dst ≤ ord := (Nat.le_add_right ..).trans he
  have hu := file_spec h.rows h.rowsEnd
    (he.trans ((Nat.le_add_right ..).trans h.room)) h.wide h.headers
  have hp := h.order.keep hu.window (.inl (by rw [pos,List.length_map,Arena.length_eq]; exact h.permEnd))
  obtain ⟨hv,pv,cv⟩ := order_spec hp h.wide (h.permEnd.trans hd) (h.room.trans_eq hu.window.size.symm)
  refine ⟨(hu.window.widen le_rfl (he.trans (Nat.le_add_right ..))).trans
    (hv.widen hd le_rfl),hu.packed.keep hv (.inl he),pv,?_⟩
  exact (congrArg₂ (· + ·) hu.probes cv).trans (by rw [source_size,entries G a o]; ring)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
