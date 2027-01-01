import MathProofs.DyadicRank.StoredBodyStream

/-! The body preserves a primal and an arbitrary tangent simultaneously.
Use the full port address for the tangent, and a zero-based index for
the loaded value. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk StoredLift StoredUniform
variable {n p q r : ℕ}

abbrev PairMod (q : ℕ) := ZMod q × ZMod q

def combineJet : Bool → PairMod q → PairMod q → PairMod q
  | false, x, y => (x.1+y.1, x.2+y.2)
  | true, x, y => (x.1*y.1, x.2*y.1 + y.2*x.1)

def castJet (q : ℕ) (x : Jet) : PairMod q := (x.1, x.2)

theorem cast_op (c : Bool) (x y : Jet) :
    combineJet c (castJet q x) (castJet q y) = castJet q (Jet.op c x y) := by
  cases c <;> simp [combineJet, castJet, Jet.op, Jet.plus, Jet.times]

def signal (v d : ℕ → ZMod q) (j : ℕ) : PairMod q := (v ((j-1)/2),d j)

theorem lower_read (v d : ℕ → ZMod q) (t : Code) (h : legal (address r) t) {j : ℕ}
    (hj : live (address r) t j) :
    let u := lower q t ++ ports v r
    let y := read combineJet (signal v d) (address r) t j
    Stream.values u j = y.1 ∧ flow d u j = y.2 := by
  induction t generalizing j with
  | nil =>
    obtain ⟨i,hi,rfl⟩ := input_slot hj
    obtain ⟨hl,hv⟩ := ports_read v hi
    have hd := flow_leaf d (show address i ∈ Stream.leaves (ports v r) by
      rwa [← (ports_spec v r).2.2.2])
    change Stream.values (ports v r) (address i) = v ((address i-1)/2) ∧
      flow d (ports v r) (address i) = d (address i)
    rw [show (address i-1)/2 = i by unfold address; omega]
    exact ⟨hv,hd⟩
  | cons g t ih =>
    rw [live] at hj
    change Stream.values (.gate (opOf q g) :: (lower q t ++ ports v r)) j = _ ∧
      flow d (.gate (opOf q g) :: (lower q t ++ ports v r)) j = _
    rcases hj with rfl | hj
    · obtain ⟨hx,dx⟩ := ih h.1 h.2.1
      obtain ⟨hy,dy⟩ := ih h.1 h.2.2
      cases g with
      | mk c x y =>
        cases c <;> simp [Stream.values,Stream.dst,Stream.eval,flow,Stream.recOf,
          lower_cursor,opOf,Heap.result,differential,gains,StoredWalk.read,combineJet,hx,hy,dx,dy]
    · have hl := lower_live q v t hj
      rw [Stream.old_value hl,flow_old hl,(prior combineJet (signal v d) hj g).2]
      exact ih h.1 hj

def loadRow (p : ℕ) (a : Fin n) (u : List ℕ) (v d : Weight q) :=
  signal (assign n a.val u v) (tangent n (width p n) u v d)

theorem program_read (p : ℕ) (N : Graph n) (a : Fin n) (u : List ℕ) (v d : Weight q) :
    let c := program q p N a
    (primal c v u,deriv c v d u) =
      eval combineJet (loadRow p a u v d) (formula p N a) := by
  obtain ⟨hl,ho,he⟩ := generate_spec combineJet (loadRow p a u v d) p N a
  rw [← he]
  obtain ⟨hx,hd⟩ := lower_read (r := width p n) (assign n a.val u v)
    (tangent n (width p n) u v d) (generate p N a).1 hl ho
  exact Prod.ext hx hd

end DyadicRank.StoredBody
