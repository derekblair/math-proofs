import MathProofs.TomarPencil.ChartIndex

/-! Normalizing the first cyclic order changes the names of classes
and fifth symbols. The square indices stay fixed. -/
namespace TomarPencil.Mixed

def sumI (i k : Ix) : Ix := modI (i.val + k.val)
def standardMap (k i : Ix) := sumI i k

theorem standard_read : labelsOf standardMap = sheet standard := by rfl

theorem standard_latin : LatinMap standardMap := by
  have h : ∀ k i j : Ix, standardMap k i = standardMap k j → i = j := by decide
  have g : ∀ i k j : Ix, standardMap k i = standardMap j i → k = j := by decide
  exact ⟨fun k _ _ => h k _ _,fun i _ _ => g i _ _⟩

theorem onto3 {α : Type*} {f : Ix → α} (h : Function.Injective f)
    {s : Finset α} (size : s.card = 3) (sub : ∀ i, f i ∈ s) :
    ∀ x ∈ s, ∃ i, f i = x := by
  classical
  have eq : Finset.univ.image f = s := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr (fun i _ => sub i)) (by
      rw [Finset.card_image_of_injective _ h,Finset.card_univ,size]; decide)
  intro x k
  obtain ⟨i,_,a⟩ := Finset.mem_image.mp (eq.symm ▸ k : x ∈ Finset.univ.image f)
  exact ⟨i,a⟩

theorem to3 {f : Ix → Ix} (h : Function.Injective f) (c : Ix) : ∃ i, f i = c :=
  onto3 h (s := Finset.univ) (by decide) (fun _ => Finset.mem_univ _) c (Finset.mem_univ _)

def changeX (v : Rule) (i : Ix) := modI (v.s*v.t*i.val)
def changeC (v : Rule) (c : Ix) := modI (v.t*c.val+v.u)

theorem changes {r : Rule} (b : r.valid) :
    Function.Injective (changeX r) ∧ Function.Injective (changeC r) ∧
      ∀ k i, read3 (read3 (sheet r) k) (changeX r i) = (changeC r (standardMap k i)).val := by
  have all : rules.all (fun v => decide (∀ i j : Ix,
      (changeX v i = changeX v j → i = j) ∧ (changeC v i = changeC v j → i = j) ∧
      read3 (read3 (sheet v) i) (changeX v j) = (changeC v (standardMap i j)).val)) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all r (Rule.mem b))
  exact ⟨fun i j => (h i j).1,fun i j => (h i j).2.1,fun k i => (h k i).2.2⟩

theorem LatinMap.standardize {f : Ix → Ix → Ix} (h : LatinMap f) :
    ∃ u v : Ix → Ix, Function.Injective u ∧ Function.Injective v ∧
      ∀ k i, f k (u i) = v (standardMap k i) := by
  obtain ⟨r,b,g⟩ := affine h.latin
  obtain ⟨s,t,w⟩ := changes b
  refine ⟨_,_,s,t,fun k i => Fin.ext ?_⟩
  have eq := w k i
  rw [← g] at eq
  simpa only [labelsOf,read_arr,vec] using eq

noncomputable def LatinMap.inv {f : Ix → Ix → Ix} (h : LatinMap f) (k c : Ix) :=
  (to3 (h.1 k) c).choose

theorem LatinMap.inv_eq {f : Ix → Ix → Ix} (h : LatinMap f) (k c : Ix) :
    f k (h.inv k c) = c := (to3 (h.1 k) c).choose_spec

theorem index_read {f : Ix → Ix} (h : Function.Injective f) (x : Ix) :
    indexOf (vec f) (f x).val = x.val := by
  have e (i j : Ix) : (f i).val = (f j).val ↔ i = j :=
    ⟨fun t => h (Fin.ext t),fun t => t ▸ rfl⟩
  rcases three x with rfl|rfl|rfl <;> simp [indexOf,vec,array3,e]

theorem reordered {f : Ix → Ix → Ix} (h : LatinMap f) (g : Ix → Ix → Ix → ℕ) :
    reorder (labelsOf f) (cube g) = cube fun k l c => g k l (h.inv k c) := by
  apply tri_ext
  intro k
  apply tri_ext
  intro l
  apply tri_ext
  intro c
  have formula : read3 (reorder (labelsOf f) (cube g)) k =
      (panel (g k)).map fun w => (Tri.tab (indexOf (vec (f k)))).map w.at3 := by
    rcases three k with rfl|rfl|rfl <;> rfl
  have e := index_read (h.1 k) (h.inv k c)
  rw [h.inv_eq] at e
  rw [formula,map_read,map_read,tab_read,e]
  change read3 _ (h.inv k c) = _
  simp only [cube,panel,read_arr]

end TomarPencil.Mixed
