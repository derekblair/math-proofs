import URMClean

namespace URMForestLift.Reduction.Summary.Bits.RowJoin
open Finset

variable {b n k m j : ℕ}

def Allowed (a : Fin b → Bool) (z : V b n k) := onBag true a z = true

theorem allowed_bag (a : Fin b → Bool) (x : Fin b) :
    Allowed a (embed b n k (.inl x)) ↔ a x = true := by
  simp [Allowed,onBag]

theorem allowed_private (a : Fin b → Bool) (i : Fin n ⊕ Fin k) :
    Allowed a (embed b n k (.inr i)) := by
  simp [Allowed,onBag]

/-- Any private renumbering is allowed here. The assertion concerns only
avoidance of unused slots, independent of the forest certificate. -/
theorem clean_map (s : Row b n m) (hs : Clean s) {P : Type}
    (f : Vertex b n → P) (Q : P → Prop)
    (bag_ok : ∀ x, s.1 x = true → Q (f (.inl x))) (other : ∀ i, Q (f (.inr i)))
    (e : Fin m) : Q (f (s.2.2.1 e).1) ∧ Q (f (s.2.2.1 e).2) := by
  have ok (z : Vertex b n) (h : (s.2.2.1 e).1 = z ∨ (s.2.2.1 e).2 = z) :
      Q (f z) := by
    cases z with
    | inl x =>
      apply bag_ok x
      cases hx : s.1 x with
      | true => rfl
      | false => exact (not_or.mpr ((hs.unused x hx).2 e) h).elim
    | inr i => exact other i
  exact ⟨ok _ (.inl rfl),ok _ (.inr rfl)⟩

variable {l : ℕ} (a d : Fin b → Bool) (u : V b n k → ℕ)
    (w : Fin l → ℕ ×ₗ Bool) (p : Fin l → V b n k × V b n k) (old : Finset (V b n k))

def scanSlots : Option (Output.Entry b) :=
  (Output.runAll (bag b n k) (terminals n k a) (onBag false d) u w p old).map
    (Output.resize (bag_card b n k))

theorem scanSlots_iff : (scanSlots a d u w p old).isSome = true ↔
    ∀ i, (ofLex (w i)).2 = false →
      i ∈ accepted p w (fun e => e ∈ (univ : Finset (Fin l))) := by
  unfold scanSlots
  rw [Option.isSome_map,Output.runAll_iff]

theorem scanSlots_proper (cover : ∀ x, a x = false → d x = false)
    (ends_ok : ∀ i, Allowed a (p i).1 ∧ Allowed a (p i).2)
    {z} (hz : scanSlots a d u w p old = some z) : Output.Proper z := by
  unfold scanSlots at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  apply Output.proper_resize
  refine Output.runAll_proper (bag b n k) (terminals n k a) (onBag false d)
    u w p old (filter_subset _ _) ?_ ?_ hy
  · intro x hx out
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    cases hi : a i with
    | false => simpa [onBag] using cover i hi
    | true => exact (out ((terminals_mem (n := n) (k := k) a i).mpr hi)).elim
  · have aux (x : V b n k) (h : Allowed a x) (hx : x ∈ bag b n k) :
        x ∈ terminals n k a := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (terminals_mem (n := n) (k := k) a i).mpr
        ((allowed_bag (n := n) (k := k) a i).mp h)
    exact fun i => ⟨aux _ (ends_ok i).1,aux _ (ends_ok i).2⟩

variable (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

def combine : Option (Output.Entry b) :=
  (branch s t c).map (Output.resize (bag_card b n k))

theorem combine_iff : (combine s t c).isSome = true ↔
    ∀ i : Fin m ⊕ Fin j, flag s t i = true →
      finSumFinEquiv i ∈ accepted (ends s t) (weights s t c)
        (fun e => e ∈ (univ : Finset (Fin (m+j)))) := by
  unfold combine
  rw [Option.isSome_map,branch_iff]

theorem combine_proper (hs : Clean s) (ht : Clean t) {z}
    (hz : combine s t c = some z) : Output.Proper z := by
  have h (i : Fin b) : t.1 i = s.1 i := ((order_spec s t c).1 i).2.1
  refine scanSlots_proper s.1 (unionCover (decode s) (decode t)) (rank s t c)
    (weights s t c) (ends s t) (terminals n k s.1) ?_ ?_ hz
  · intro i hi
    simp [unionCover,decode,(hs.unused i hi).1,(ht.unused i ((h i).trans hi)).1]
  · intro e
    unfold ends
    cases (finSumFinEquiv : Fin m ⊕ Fin j ≃ _).symm e with
    | inl i =>
      exact clean_map s hs (fun x => embed b n k (x.map id Sum.inl)) (Allowed s.1)
        (fun x hx => (allowed_bag _ _).mpr hx) (fun _ => allowed_private _ _) i
    | inr i =>
      exact clean_map t ht (fun x => embed b n k (x.map id Sum.inr)) (Allowed s.1)
        (fun x hx => (allowed_bag _ _).mpr ((h x).symm.trans hx))
        (fun _ => allowed_private _ _) i

end URMForestLift.Reduction.Summary.Bits.RowJoin

#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.allowed_bag
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.allowed_private
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.clean_map
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.scanSlots_iff
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.scanSlots_proper
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.combine_iff
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.combine_proper
