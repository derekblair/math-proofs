import MathProofs.HasseJump.ExtremaView

/-! # Coalescing colours uses only old extrema -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq K]

def sources (X : Finset (Pin K)) (q : K → K) (j : Pin K) :=
  X.filter fun i => q i.1 = j.1 ∧ i.2 = j.2

variable {A : Finset V} {c : V → K} {q : K → K}

theorem group_cover (j : Pin K) (x : V) :
    x ∈ group A (q ∘ c) j.1 ↔
      ∃ i ∈ sources (pins A c) q j, x ∈ group A c i.1 := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := mem_filter.mp h
    exact ⟨(c x,j.2),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ a,mem_univ _⟩,e,rfl⟩,mem_filter.mpr ⟨a,rfl⟩⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨a,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,(congrArg q e).trans (mem_filter.mp hi).2.1⟩

theorem group_separate {j i k : Pin K}
    (a : i ∈ sources (pins A c) q j) (b : k ∈ sources (pins A c) q j)
    {x : V} (u : x ∈ group A c i.1) (v : x ∈ group A c k.1) : i = k :=
  Prod.ext ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
    ((mem_filter.mp a).2.2.trans (mem_filter.mp b).2.2.symm)

variable [Nonempty K]

def paint (X Y : Finset (Pin K)) (q : K → K) (s : View K) : View K :=
  let J := sources X q
  norm Y (fun j => s.1 (pick (J j) j.2 s.1))
    (fun j => Ready (J j) j.2 s.1 s.2)

variable [Nonempty V]

theorem paint_view (A : Finset V) (c : V → K) (q : K → K) (S : Arcs V) (f : V → ℕ) :
    paint (pins A c) (pins A (q ∘ c)) q (view A c S f) = view A (q ∘ c) S f := by
  let J := sources (pins A c) q
  let p := witness A c f
  let s := view A c S f
  let g := f ∘ p
  have cmp : Same (pins A c) g s.1 := view_order _ _ _ _
  have sub (j) : J j ⊆ pins A c := filter_subset _ _
  have live (j) (hj : j ∈ pins A (q ∘ c)) : (J j).Nonempty := by
    obtain ⟨x,hx⟩ := present.mp hj
    obtain ⟨i,hi,_⟩ := (group_cover j x).mp hx
    exact ⟨i,hi⟩
  have ok (j) (i) (hi : i ∈ J j) : Best (group A c i.1) j.2 f (p i) := by
    rw [← (mem_filter.mp hi).2.2]
    exact witness_best (sub j hi) f
  let k := fun j : Pin K => pick (J j) j.2 s.1
  have hit (j) (hj : j ∈ pins A (q ∘ c)) :
      Best (group A (q ∘ c) j.1) j.2 f (p (k j)) := by
    have b : Best (J j) j.2 s.1 (k j) := picked (live j hj) _ _
    exact (best_group (group_cover j) p (ok j)).mpr
      ⟨k j,(best_same (sub j) cmp).mpr b,ok j _ b.1⟩
  have mem (j) (hj : j ∈ pins A (q ∘ c)) : k j ∈ pins A c :=
    sub j (picked (live j hj) j.2 s.1).1
  apply norm_eq
  · intro i hi j hj
    change s.1 (k i) ≤ s.1 (k j) ↔
      f (witness A (q ∘ c) f i) ≤ f (witness A (q ∘ c) f j)
    rw [← (hit i hi).eq (witness_best hi f),
      ← (hit j hj).eq (witness_best hj f)]
    exact (cmp _ (mem i hi) _ (mem j hj)).symm
  · intro j _
    refine Iff.trans ?_ (ready_group (group_cover j)
      (fun _ a _ b _ u v => group_separate a b u v) p (ok j) (Vacant S j.2)).symm
    apply ready_same (sub j) cmp.symm
    intro i hi
    rw [view_slot (sub j hi)]
    unfold unused
    rw [(mem_filter.mp hi).2.2]

end
end HasseJump.Extrema
