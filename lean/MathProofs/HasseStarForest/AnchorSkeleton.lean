import MathProofs.HasseStarForest.BlockShuffle
import MathProofs.HasseStarForest.ResidualMatching

namespace HasseStarForest.AnchorSkeleton
open AnchorPartition BucketOrder OracleResidue WindowOracle BlockShuffle
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [PartialOrder X] (s : Finset X)

def via (x y : X) : Prop := x = y ∨ ∃ a ∈ s, x ≤ a ∧ a ≤ y

omit [Fintype X] in
theorem sound {x y : X} : via s x y → x ≤ y
  | .inl e => e.le
  | .inr ⟨_, _, h, k⟩ => h.trans k

@[instance_reducible] def skeleton : PartialOrder X where
  le := via s
  lt x y := via s x y ∧ ¬ via s y x
  le_refl _ := .inl rfl
  le_antisymm _ _ h k := le_antisymm (sound s h) (sound s k)
  le_trans := by
    intro x y z h k
    rcases h with rfl | ⟨a, ha, l, u⟩
    · exact k
    exact .inr ⟨a, ha, l, u.trans (sound s k)⟩

def signature (x : X) : Finset X × Finset X :=
  (s.filter (· ≤ x), s.filter (x ≤ ·))

def classes := Finset.univ.image (signature s)

theorem classes_le : (classes s).card ≤ Fintype.card X :=
  Finset.card_image_le.trans_eq Finset.card_univ

def block (x : X) := Fintype.equivFin ↥(classes s)
  ⟨signature s x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem same (x y : X) : block s x = block s y ↔
    ∀ a ∈ s, (a ≤ x ↔ a ≤ y) ∧ (x ≤ a ↔ y ≤ a) := by
  simp only [block, Equiv.apply_eq_iff_eq, Subtype.mk.injEq, signature, Prod.mk.injEq, Finset.ext_iff,
    Finset.mem_filter]
  constructor
  · rintro ⟨l,u⟩ a ha
    exact ⟨by simpa [ha] using l a, by simpa [ha] using u a⟩
  · intro h
    constructor <;> intro a <;> by_cases ha : a ∈ s
    · simp [ha, (h a ha).1]
    · simp [ha]
    · simp [ha, (h a ha).2]
    · simp [ha]

omit [Fintype X] in
theorem covered :
    letI := skeleton s
    ∀ x y : X, x ⋖ y → x ∈ Set.range (inclusion s) ∨ y ∈ Set.range (inclusion s) := by
  intro x y h
  have v : via s x y := h.1.1
  rcases v with e | ⟨a, ha, l, u⟩
  · exact (h.1.2 (.inl e.symm)).elim
  by_cases e : x = a
  · exact .inl ⟨⟨a,ha⟩,e.symm⟩
  by_cases f : y = a
  · exact .inr ⟨⟨a,ha⟩,f.symm⟩
  have xa : via s x a := .inr ⟨a,ha,l,le_rfl⟩
  have ay : via s a y := .inr ⟨a,ha,le_rfl,u⟩
  exact (h.2 ⟨xa,fun k => e (le_antisymm l (sound s k))⟩
    ⟨ay,fun k => f (le_antisymm (sound s k) u)⟩).elim

theorem uniform : let b := block s; letI := skeleton s; Uniform b := by
  intro b x y u v h hu hv
  have w : via s x y := h.1
  rcases w with e | ⟨a, ha, l, r⟩
  · exact (h.2 (.inl e.symm)).elim
  have p := (same s u x).mp hu a ha
  have q := (same s v y).mp hv a ha
  refine ⟨.inr ⟨a,ha,p.2.mpr l,q.1.mpr r⟩, fun back => ?_⟩
  have eq := le_antisymm ((p.2.mpr l).trans (q.1.mpr r)) (sound s back)
  subst v
  exact h.2 (show via s y x from
    .inr ⟨a,ha,q.2.mp (p.2.mpr l),p.1.mp (q.1.mpr r)⟩)

def retained (x y : X) := via s x y ∨ (block s x = block s y ∧ x ≤ y)

def Aligned : Prop := ∀ x y : X, x ⋖ y → x ∉ s → y ∉ s → block s x = block s y

theorem extensions (ok : Aligned s) :
    LinearExtensions X (retained s) = LinearExtensions X (· ≤ ·) := by
  unfold LinearExtensions
  congr 1
  funext f
  apply propext
  constructor
  · intro h
    suffices Monotone f from fun _ _ l => this l
    let : LocallyFiniteOrder X := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
    apply (monotone_iff_forall_covBy f).mpr
    intro x y e
    apply h
    by_cases hx : x ∈ s
    · exact .inl (.inr ⟨x,hx,le_rfl,e.lt.le⟩)
    by_cases hy : y ∈ s
    · exact .inl (.inr ⟨y,hy,e.lt.le,le_rfl⟩)
    exact .inr ⟨ok x y e hx hy,e.lt.le⟩
  · intro h x y l
    exact h x y (l.elim (sound s) And.right)

set_option maxHeartbeats 400000 in
theorem count (ok : Aligned s) :
    Nat.card (LinearExtensions X (· ≤ ·)) *
      (∏ i, (Fintype.card (Block (block s) i)).factorial) =
      (letI := skeleton s; answers (inclusion s)) *
      ∏ i, Nat.card (LinearExtensions (Block (block s) i) (fun x y => x.val ≤ y.val)) := by
  rw [← extensions s ok]
  exact @BlockShuffle.count X _ _ (block s) (skeleton s) (· ≤ ·) _ _ (inclusion s)
    (uniform s) (covered s)

end
end HasseStarForest.AnchorSkeleton
