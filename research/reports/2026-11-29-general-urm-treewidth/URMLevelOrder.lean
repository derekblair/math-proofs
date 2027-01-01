import URMCutOptimum

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
variable {α β : Type} [LinearOrder α] [LinearOrder β]

def asc (A : Finset α) := A.sort (· ≤ ·)

theorem asc_eq {xs : List α} {A : Finset α} (ord : xs.Pairwise (· ≤ ·))
    (nd : xs.Nodup) (mem : ∀ i, i ∈ xs ↔ i ∈ A) : xs = asc A := by
  unfold asc
  apply List.Perm.eq_of_pairwise' ord (Finset.pairwise_sort A (· ≤ ·))
  apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup A (· ≤ ·))).mpr
  intro i
  rw [mem,mem_sort]

theorem asc_image (A : Finset α) {f : α → β} (hf : StrictMono f) :
    asc (A.image f) = (asc A).map f := by
  symm
  apply asc_eq
  · rw [List.pairwise_map]
    exact (Finset.pairwise_sort A (· ≤ ·)).imp (fun h => hf.monotone h)
  · exact (Finset.sort_nodup A (· ≤ ·)).map hf.injective
  · intro i
    simp [asc]

theorem asc_filter {A D : Finset α} (sub : D ⊆ A) :
    (asc A).filter (fun i => decide (i ∈ D)) = asc D := by
  apply asc_eq
  · exact (Finset.pairwise_sort A (· ≤ ·)).filter _
  · exact (Finset.sort_nodup A (· ≤ ·)).filter _
  · intro i
    simp only [asc,List.mem_filter,mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem mem_emb (A : Finset α) {f : α → β} (hf : StrictMono f) (x : α) :
    f x ∈ A.image f ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact hf.injective e ▸ hy
  · exact mem_image_of_mem f

/-- Simultaneously move a finite set and every subset of interest. -/
theorem align_set (A B : Finset ℚ) (size : A.card = B.card) :
    ∃ f : ℚ ↪o ℚ, A.image f = B := by
  let e : ↥A ≃o ↥B := (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin size.symm)
  obtain ⟨f,pin⟩ := Piece.align (fun i : ↥A => i.val) (fun i => (e i).val)
    (fun _ _ => e.le_iff_le.symm)
  refine ⟨f,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [show f y = (e ⟨y,hy⟩).val from pin ⟨y,hy⟩]
    exact (e ⟨y,hy⟩).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i.val,i.property,(pin i).trans (congrArg Subtype.val hi)⟩

theorem maps_eq {X Y : Type} {xs : List X} {f g : X → Y}
    (h : xs.map f = xs.map g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact head
    · exact ih tail _ mem

theorem fixed_image {A : Finset ℚ} (f g : ℚ ↪o ℚ) (eq : A.image f = A.image g) :
    ∀ x ∈ A, f x = g x := by
  have maps : (asc A).map f = (asc A).map g := by
    rw [← asc_image A f.strictMono,← asc_image A g.strictMono,eq]
  intro x hx
  exact maps_eq maps x (by simpa [asc] using hx)

theorem same_values {I : Type} [Fintype I] (p q : I → ℚ)
    (cmp : ∀ i j, p i ≤ p j ↔ q i ≤ q j)
    (eq : univ.image p = univ.image q) : ∀ i, p i = q i := by
  obtain ⟨f,h⟩ := Piece.align p q cmp
  have image : (univ.image p).image unitScale = (univ.image p).image f := by
    have idEq : (univ.image p).image unitScale = univ.image p := by
      change (univ.image p).image id = _
      rw [image_id]
    rw [idEq,image_image]
    exact eq.trans (image_congr fun i _ => (h i).symm)
  intro i
  exact (fixed_image unitScale f image (p i) (mem_image_of_mem p (mem_univ i))).trans (h i)

def mask (A D : Finset α) : Profile := (asc A).map fun i => decide (i ∈ D)

theorem mask_image (A D : Finset α) {f : α → β} (hf : StrictMono f) :
    mask (A.image f) (D.image f) = mask A D := by
  simp only [mask,asc_image A hf,List.map_map,Function.comp_def,mem_emb D hf]

theorem mask_project {A D K : Finset α} (h : D ⊆ A) (k : K ⊆ D) :
    URMSignedRank.Fiber.project (mask A D) (mask D K) = mask A K := by
  unfold mask
  rw [← asc_filter h]
  generalize asc A = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases d : x ∈ D
    · simp [d,URMSignedRank.Fiber.project,ih]
    · have no : x ∉ K := fun a => d (k a)
      simp [d,no,URMSignedRank.Fiber.project,ih]

theorem scale_mono (f : ℚ ↪o ℚ) : StrictMono (scale f) := by
  intro x y h
  exact f.strictMono (by exact_mod_cast h)

theorem erase_mask {A : Finset ℚ} {D K : Finset ℕ} (f : ℚ ↪o ℚ)
    (sub : D.image (scale f) ⊆ A) (k : K ⊆ D) :
    URMSignedRank.Fiber.project (mask A (D.image (scale f))) (retained D K) = mask A (K.image (scale f)) := by
  change URMSignedRank.Fiber.project _ (mask D K) = _
  rw [← mask_image D K (scale_mono f)]
  exact mask_project sub (image_subset_image k)

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.asc_eq
#print axioms URMForestLift.Reduction.Cut.Census.asc_image
#print axioms URMForestLift.Reduction.Cut.Census.asc_filter
#print axioms URMForestLift.Reduction.Cut.Census.mem_emb
#print axioms URMForestLift.Reduction.Cut.Census.align_set
#print axioms URMForestLift.Reduction.Cut.Census.maps_eq
#print axioms URMForestLift.Reduction.Cut.Census.fixed_image
#print axioms URMForestLift.Reduction.Cut.Census.same_values
#print axioms URMForestLift.Reduction.Cut.Census.mask_image
#print axioms URMForestLift.Reduction.Cut.Census.mask_project
#print axioms URMForestLift.Reduction.Cut.Census.scale_mono
#print axioms URMForestLift.Reduction.Cut.Census.erase_mask
