import URMProgram
import MathProofs.URMTreewidth.DP

namespace URMForestLift.Reduction
open Finset

namespace Output

/-- The increasing enumeration of an image gives back the original
increasing array. This also handles the empty array. -/
theorem enumerate_image {b n : ℕ} (f : Fin b → Fin n)
    (mono : StrictMono f) (h : (univ.image f).card = b) (i : Fin b) :
    (univ.image f).orderEmbOfFin h i = f i := by
  refine congrFun (URMTreewidth.strictMono_eq_of_range'
    ((univ.image f).orderEmbOfFin h).strictMono mono ?_) i
  intro x
  change x ∈ Set.range (⇑((univ.image f).orderEmbOfFin h)) ↔ x ∈ Set.range f
  rw [Finset.range_orderEmbOfFin]
  simp [Set.mem_range]

/-- Eliminate the dimension cast before reading the two bag vectors. -/
theorem resize_read {V : Type} [LinearOrder V] {B : Finset V} {b : ℕ}
    (h : B.card = b) (s : Entry B.card) (a d : V → Bool)
    (ha : s.2.2.1.1 = a ∘ B.orderEmbOfFin rfl)
    (hd : s.2.2.1.2.1 = d ∘ B.orderEmbOfFin rfl) :
    (resize h s).2.2.1.1 = a ∘ B.orderEmbOfFin h ∧
    (resize h s).2.2.1.2.1 = d ∘ B.orderEmbOfFin h ∧
    (resize h s).2.2.2 = s.2.2.2 := by
  subst b
  exact ⟨ha,hd,rfl⟩

end Output

namespace Summary.Bits
variable {b n k m : ℕ}

structure Emitted (z : Output.Entry b) (a d : Fin b → Bool) : Prop where
  active : z.2.2.1.1 = a
  covered : z.2.2.1.2.1 = d
  sign : ∃ h : ℕ, z.2.2.2 = (-1 : ℤ)^h

namespace RowJoin

theorem bag_index (i : Fin b) :
    (bag b n k).orderEmbOfFin (bag_card b n k) i = embed b n k (.inl i) := by
  refine Output.enumerate_image (fun x => embed b n k (.inl x)) ?_ (bag_card b n k) i
  intro x y h
  exact (show x.val < y.val from h)

/-- The readback is in slot order even though the carrier is a larger
finite type and the result has been cast along a cardinality equality. -/
theorem scan_read (a d : Fin b → Bool) (u : V b n k → ℕ)
    (w : Fin m → ℕ ×ₗ Bool) (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))
    {z} (hz : scanSlots a d u w p old = some z) : Emitted z a d := by
  unfold scanSlots Output.runAll Output.emit at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  have read := Output.resize_read (bag_card b n k)
    (Output.entry (bag b n k) (terminals n k a) old univ (onBag false d) u w c)
    (fun x => decide (x ∈ terminals n k a)) (onBag false d) rfl rfl
  refine ⟨read.1.trans ?_,read.2.1.trans ?_,⟨_,read.2.2⟩⟩
  · funext i
    simp [bag_index,terminals_mem]
  · funext i
    simp [bag_index,onBag]

end RowJoin

theorem canonical_flags (s : Row b n m) :
    (canonical s).1 = s.1 ∧ (canonical s).2.1 = s.2.1 := by
  have h := canonical_label s
  unfold label at h
  obtain ⟨f,g,e⟩ := (key_eq _ _ _ _ _ _).mp h
  have a := (agrees_iff (decode (canonical s)) (decode s) f g).mpr e
  exact ⟨funext a.1,funext a.2.1⟩

theorem Forget.read (s : Row b n m) (x : Fin b) {z}
    (hz : Forget.branch s x = some z) :
    (s.1 x = true → s.2.1 x = true) ∧
      Emitted z (Forget.clear x s.1) (Forget.clear x s.2.1) := by
  unfold Forget.branch at hz
  split at hz
  · exact ⟨by assumption,RowJoin.scan_read _ _ _ _ _ _ hz⟩
  · contradiction

theorem Edge.read (s : Row b n m) (x y : Fin b) (take : Bool) {z}
    (hz : Edge.branch s x y take = some z) :
    (take = true → Edge.Active s x y ∧ s.2.1 x = false ∧ s.2.1 y = false ∧
      vertexRank s x = vertexRank s y) ∧ Emitted z s.1 (Edge.covered s x y take) := by
  unfold Edge.branch at hz
  split at hz
  next active =>
    split at hz
    next permitted =>
      exact ⟨fun h => ⟨active,permitted h⟩,RowJoin.scan_read _ _ _ _ _ _ hz⟩
    next => contradiction
  next =>
    cases take with
    | true => contradiction
    | false =>
      simp only [Bool.false_eq_true,if_false,Option.some.injEq] at hz
      subst z
      exact ⟨by simp,⟨rfl,by funext i; simp [Edge.covered],0,by simp⟩⟩

theorem RowJoin.read {j : ℕ} (s : Row b n m) (t : Row b k j)
    (c : ↥(RowJoin.orders s t)) {z} (hz : RowJoin.combine s t c = some z) :
    Compatible s.1 (decode s) (decode t) ∧
      Emitted z s.1 (unionCover (decode s) (decode t)) :=
  ⟨(mem_filter.mp c.property).2.1,
    RowJoin.scan_read s.1 (unionCover (decode s) (decode t)) (RowJoin.rank s t c)
      (RowJoin.weights s t c) (RowJoin.ends s t) (RowJoin.terminals n k s.1) hz⟩

end Summary.Bits
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Output.enumerate_image
#print axioms URMForestLift.Reduction.Output.resize_read
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.bag_index
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.scan_read
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_flags
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.read
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.read
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.read
