import MathProofs.Erdos151.RamseyEdges

/-! Finite extension tests. X is a neighborhood list on q vertices.
L assigns to each of those vertices a subset of the d neighbors
of the omitted root. Neither depends on the ambient vertex type.
Set full to false only when the root is frozen. Missing edges away
from the root must still be covered in both modes. -/
open Finset
namespace Erdos151

set_option synthInstance.maxSize 2048 in
def layerTest (k lo r eMin eMax : ℕ) {q d : ℕ}
    (X : Fin q → Finset (Fin q)) (L : Fin q → Finset (Fin d)) (full : Bool := true) : Bool :=
  decide (
    (∀ i, i ∉ X i ∧ (full = true → 0 < (L i).card) ∧
      lo ≤ (X i).card + (L i).card ∧ (X i).card + (L i).card ≤ k ∧
      q ≤ (X i).card + r) ∧
    (∀ i j, j ∈ X i → i ∈ X j ∧ Disjoint (X i) (X j) ∧ Disjoint (L i) (L j)) ∧
    (∀ i j, i ≠ j → j ∉ X i → ¬Disjoint (X i) (X j) ∨ ¬Disjoint (L i) (L j)) ∧
    (∀ i j, j ∉ L i → ∃ z ∈ X i, j ∈ L z) ∧
    (∀ j, let t := (univ.filter fun i => j ∈ L i).card + 1
          lo ≤ t ∧ t ≤ k) ∧
    (full = true → 2 * (q + d + 1) + d * d ≤
      (∑ i, (L i).card) + d + d * (k + 2) + 2) ∧
    (2 * eMin ≤ ∑ i, (X i).card) ∧ (∑ i, (X i).card) ≤ 2 * eMax ∧
    (∀ I : Finset (Fin q), (∀ i ∈ I, Disjoint I (X i)) →
      I.card < k ∧ I.card + d ≤ k + (I.biUnion L).card))

def NoLayer (k lo r q d eMin eMax : ℕ) : Prop :=
  ∀ (X : Fin q → Finset (Fin q)) (L : Fin q → Finset (Fin d)),
    layerTest k lo r eMin eMax X L = false

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v x y : V}

theorem numbering {q : ℕ} (n : S.card = q) :
    ∃ f : Fin q → V, Function.Injective f ∧ univ.image f = S := by
  let e := (Finset.equivFinOfCardEq n).symm
  let f : Fin q → V := fun i => (e i).val
  refine ⟨f,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  ext x
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (e i).property
  · intro m
    obtain ⟨i,hi⟩ := e.surjective ⟨x,m⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

def CoversAway (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ v → y ≠ v → x ≠ y → ¬ G.Adj x y →
    ∃ z ∈ S, G.Adj x z ∧ G.Adj y z

theorem Thin.across (h : Thin G S k) (c : CoversAway G S v) (m : v ∈ S) (i : x ∈ dual G S v)
    (p : y ∈ neighborsIn G S v) (no : ¬ G.Adj x y) :
    ∃ z ∈ dual G S v, G.Adj x z ∧ G.Adj z y := by
  obtain ⟨mx,xv,vx⟩ := mem_dual.mp i
  obtain ⟨my,vy⟩ := mem_neighbors.mp p
  have ne : x ≠ y := by rintro rfl; exact vx vy
  obtain ⟨z,mz,xz,yz⟩ := c mx my xv vy.ne.symm ne no
  have zv : z ≠ v := by rintro rfl; exact vx xz.symm
  exact ⟨z,mem_dual.mpr ⟨mz,zv,fun e => h.tf m my mz vy e yz⟩,xz,yz.symm⟩

/- A test can use the exact mass of the full graph and recognize
the degrees of the root's neighbors among the sizes of the rows. -/
set_option synthInstance.maxSize 2048 in
theorem Thin.extension_count {q d lo r a b : ℕ}
    {full : Bool} (h : Thin G S (k + 2)) (c : CoversAway G S v)
    (sat : full = true → Saturated G S (k + 2)) (m : v ∈ S)
    (n : (dual G S v).card = q) (deg : (neighborsIn G S v).card = d)
    (low : ∀ x ∈ S, lo ≤ (neighborsIn G S x).card)
    (ram : ∀ T : Finset V, RamseyOn T r (k + 1))
    (lb : 2 * a ≤ mass G (dual G S v)) (ub : mass G (dual G S v) ≤ 2 * b)
    (no : ∀ (X : Fin q → Finset (Fin q)) (L : Fin q → Finset (Fin d)),
      (∑ i, (X i).card) + 2 * ((∑ i, (L i).card) + d) = mass G S →
      (∀ x ∈ neighborsIn G S v, ∃ j, (univ.filter fun i => j ∈ L i).card + 1 =
        (neighborsIn G S x).card) → layerTest (k + 2) lo r a b X L full = false) : False := by
  obtain ⟨f,fi,fe⟩ := numbering n
  obtain ⟨g,gi,ge⟩ := numbering deg
  let X := fun i => univ.filter fun j => G.Adj (f i) (f j)
  let L := fun i => univ.filter fun j => G.Adj (f i) (g j)
  have fq (i) : f i ∈ dual G S v := fe ▸ mem_image_of_mem f (mem_univ i)
  have gp (j) : g j ∈ neighborsIn G S v := ge ▸ mem_image_of_mem g (mem_univ j)
  have fs (i) := (mem_dual.mp (fq i)).1
  have Xeq (i) : (X i).image f = neighborsIn G (dual G S v) (f i) := by
    unfold neighborsIn
    rw [← fe,filter_image]
  have Leq (i) : (L i).image g = label G S v (f i) := by
    unfold label
    rw [← ge]
    unfold neighborsIn
    rw [filter_image]
  have cx (i) : (X i).card = (neighborsIn G (dual G S v) (f i)).card :=
    (card_image_of_injective _ fi).symm.trans (congrArg card (Xeq i))
  have cl (i) : (L i).card = (label G S v (f i)).card :=
    (card_image_of_injective _ gi).symm.trans (congrArg card (Leq i))
  have total : ∑ i, (X i).card = mass G (dual G S v) := by
    rw [sum_congr rfl (fun i _ => cx i)]
    exact (sum_image (f := fun z => (neighborsIn G (dual G S v) z).card)
      (s := univ) fi.injOn).symm.trans (by rw [fe]; rfl)
  have cross : ∑ i, (L i).card = ∑ x ∈ dual G S v, (label G S v x).card := by
    rw [sum_congr rfl (fun i _ => cl i)]
    exact (sum_image (f := fun z => (label G S v z).card)
      (s := univ) fi.injOn).symm.trans (by rw [fe])
  have row_degree (j : Fin d) : (univ.filter fun i => j ∈ L i).card + 1 =
      (neighborsIn G S (g j)).card := by
    have row : (univ.filter fun i => j ∈ L i).image f =
        neighborsIn G (dual G S v) (g j) := by
      ext z
      rw [mem_neighbors,← fe]
      simp only [mem_image,mem_filter,L,mem_univ,true_and]
      constructor
      · rintro ⟨i,a,rfl⟩
        exact ⟨⟨i,rfl⟩,a.symm⟩
      · rintro ⟨⟨i,rfl⟩,a⟩
        exact ⟨i,a.symm,rfl⟩
    have eq := congrArg card row
    rw [card_image_of_injective _ fi] at eq
    rw [eq,h.row_size m (gp j)]
  have count : (∑ i, (X i).card) + 2 * ((∑ i, (L i).card) + d) = mass G S := by
    have c := h.cross m
    rw [deg] at c
    rw [total,cross,c,h.mass_split m]
  have named : ∀ x ∈ neighborsIn G S v, ∃ j, (univ.filter fun i => j ∈ L i).card + 1 =
      (neighborsIn G S x).card := by
    intro x u
    rw [← ge] at u
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    exact ⟨j,row_degree j⟩
  suffices yes : layerTest (k + 2) lo r a b X L full = true by
    rw [no X L count named] at yes
    contradiction
  unfold layerTest
  rw [decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_,?_,?_,by rwa [total],by rwa [total],?_⟩
  · intro i
    rw [cx,cl,degree_split (fq i)]
    have red := h.away m
    have sz := dual_size (G := G) (fq i)
    have small := (red.away (fq i)).excludes (ram _)
    exact ⟨fun p => (mem_filter.mp p).2.ne rfl,fun f => card_pos.mpr ((sat f).label_nonempty m (fq i)),
      low _ (fs i),h.deg (fs i),by omega⟩
  · intro i j ij
    have e := (mem_filter.mp ij).2
    refine ⟨mem_filter.mpr ⟨mem_univ _,e.symm⟩,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro z p t
      exact h.tf (fs i) (fs j) (fs z) e (mem_filter.mp p).2 (mem_filter.mp t).2
    · intro z p t
      exact h.tf (fs i) (fs j) (mem_neighbors.mp (gp z)).1 e
        (mem_filter.mp p).2 (mem_filter.mp t).2
  · intro i j ne out
    obtain ⟨z,mz,u,w⟩ := c (fs i) (fs j) (mem_dual.mp (fq i)).2.1
      (mem_dual.mp (fq j)).2.1 (fi.ne ne)
      (fun e => out (mem_filter.mpr ⟨mem_univ _,e⟩))
    by_cases vz : G.Adj v z
    · have p : z ∈ neighborsIn G S v := mem_neighbors.mpr ⟨mz,vz⟩
      rw [← ge] at p
      obtain ⟨t,_,rfl⟩ := mem_image.mp p
      exact .inr fun dis => disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ t,u⟩)
        (mem_filter.mpr ⟨mem_univ t,w⟩)
    · have zv : z ≠ v := by rintro rfl; exact (mem_dual.mp (fq i)).2.2 u.symm
      have p : z ∈ dual G S v := mem_dual.mpr ⟨mz,zv,vz⟩
      rw [← fe] at p
      obtain ⟨t,_,rfl⟩ := mem_image.mp p
      exact .inl fun dis => disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ t,u⟩)
        (mem_filter.mpr ⟨mem_univ t,w⟩)
  · intro i j out
    obtain ⟨z,p,u,w⟩ := h.across c m (fq i) (gp j)
      (fun e => out (mem_filter.mpr ⟨mem_univ _,e⟩))
    rw [← fe] at p
    obtain ⟨t,_,rfl⟩ := mem_image.mp p
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,u⟩,mem_filter.mpr ⟨mem_univ _,w⟩⟩
  · intro j
    dsimp only
    rw [row_degree]
    exact ⟨low _ (mem_neighbors.mp (gp j)).1,h.deg (mem_neighbors.mp (gp j)).1⟩
  · intro f
    rw [cross,← deg,← n,dual_size m,h.cross m]
    exact (sat f).local_count m
  · intro I ind
    have sub : I.image f ⊆ dual G S v := by
      intro z p
      obtain ⟨i,_,rfl⟩ := mem_image.mp p
      exact fq i
    have ok : Independent G (I.image f) := by
      intro x y u w e
      obtain ⟨i,s,rfl⟩ := mem_image.mp u
      obtain ⟨j,t,rfl⟩ := mem_image.mp w
      exact disjoint_left.mp (ind i s) t (mem_filter.mpr ⟨mem_univ _,e⟩)
    have covers (x) (u : x ∈ I.image f) : label G S v x ⊆ (I.biUnion L).image g := by
      obtain ⟨i,s,rfl⟩ := mem_image.mp u
      rw [← Leq]
      exact image_mono g (fun _ r => mem_biUnion.mpr ⟨i,s,r⟩)
    have t := (h.away m).cap _ sub ok
    have z := h.substitute m sub ok covers
    rw [card_image_of_injective _ fi] at t z
    rw [card_image_of_injective _ gi,deg] at z
    exact ⟨by omega,z⟩

set_option synthInstance.maxSize 2048 in
theorem Saturated.extension_count {q d lo r a b : ℕ}
    (h : Saturated G S (k + 2)) (m : v ∈ S)
    (n : (dual G S v).card = q) (deg : (neighborsIn G S v).card = d)
    (low : ∀ x ∈ S, lo ≤ (neighborsIn G S x).card)
    (ram : ∀ T : Finset V, RamseyOn T r (k + 1))
    (lb : 2 * a ≤ mass G (dual G S v)) (ub : mass G (dual G S v) ≤ 2 * b)
    (no : ∀ (X : Fin q → Finset (Fin q)) (L : Fin q → Finset (Fin d)),
      (∑ i, (X i).card) + 2 * ((∑ i, (L i).card) + d) = mass G S →
      (∀ x ∈ neighborsIn G S v, ∃ j, (univ.filter fun i => j ∈ L i).card + 1 =
        (neighborsIn G S x).card) → layerTest (k + 2) lo r a b X L = false) : False := by
  exact h.toThin.extension_count (full := true)
    (fun _ _ i j _ _ => h.cover i j) (fun _ => h) m n deg low ram lb ub no

theorem Saturated.extension {q d lo r a b : ℕ}
    (h : Saturated G S (k + 2)) (m : v ∈ S)
    (n : (dual G S v).card = q) (deg : (neighborsIn G S v).card = d)
    (low : ∀ x ∈ S, lo ≤ (neighborsIn G S x).card)
    (ram : ∀ T : Finset V, RamseyOn T r (k + 1))
    (lb : 2 * a ≤ mass G (dual G S v)) (ub : mass G (dual G S v) ≤ 2 * b)
    (no : NoLayer (k + 2) lo r q d a b) : False := by
  exact h.extension_count m n deg low ram lb ub (fun X L _ _ => no X L)

end
end Erdos151
