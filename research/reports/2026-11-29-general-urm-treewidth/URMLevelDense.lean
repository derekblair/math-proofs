import URMLevelProgram

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open scoped Classical
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

noncomputable def dense (M : Finset (Sym2 V)) (p : Ranks V) : WeakOrder (satVerts M) :=
  WeakOrder.ofRatFun (fun i : ↥(satVerts M) => p i.val)

theorem ground_root (h : td.RootValid G t) (hm : IsMatching G M) :
    Graph.ground M td = satVerts M := by
  have sub : M ⊆ td.introEdges := by
    intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 _ he
  exact inter_eq_right.mpr (saturated_inside h.1 sub)

theorem dense_same (M : Finset (Sym2 V)) (p : Ranks V) :
    Same (satVerts M) p (Graph.ranks (dense M p)) := by
  intro x hx y hy
  rw [Graph.ranks,Graph.ranks,dif_pos hx,dif_pos hy,Nat.cast_le]
  exact (WeakOrder.ofRatFun_le_iff (fun i : ↥(satVerts M) => p i.val) ⟨x,hx⟩ ⟨y,hy⟩).symm

theorem dense_size (M : Finset (Sym2 V)) (p : Ranks V) :
    (dense M p).numLevels.val = ((satVerts M).image p).card := by
  change (univ.image (fun i : ↥(satVerts M) => p i.val)).card = _
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem p i.property
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩

def alphabet (n : ℕ) := univ.image fun i : Fin n => (i.val : ℚ)

theorem alphabet_card (n : ℕ) : (alphabet n).card = n := by
  have inj : Function.Injective (fun i : Fin n => (i.val : ℚ)) := by
    intro i j e
    apply Fin.ext
    exact Nat.cast_injective (R := ℚ) e
  rw [alphabet,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem full_image (ν : WeakOrder (satVerts M)) :
    (satVerts M).image (Graph.ranks ν) = alphabet ν.numLevels.val := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨ν.level ⟨i,hi⟩,mem_univ _,?_⟩
    rw [Graph.ranks,dif_pos hi]
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,rfl⟩ := ν.surj j
    exact mem_image.mpr ⟨i.val,i.property,by rw [Graph.ranks,dif_pos i.property]⟩

/-- Both orders are onto their initial intervals, so comparison
agreement determines the level count and every endpoint label. -/
theorem dense_unique {ν ω : WeakOrder (satVerts M)}
    (same : Same (satVerts M) (Graph.ranks ν) (Graph.ranks ω)) : ν = ω := by
  obtain ⟨α,h⟩ := same.move
  have e := moved_image α h
  rw [full_image,full_image] at e
  have size : ν.numLevels.val = ω.numLevels.val := by
    have k := congrArg Finset.card e
    rw [card_image_of_injective _ α.injective,alphabet_card,alphabet_card] at k
    exact k
  have fixed : (alphabet ν.numLevels.val).image α = (alphabet ν.numLevels.val).image unitScale := by
    rw [e,size]
    change _ = (alphabet ω.numLevels.val).image id
    rw [image_id]
  refine WeakOrder.ext (Fin.ext size) ?_
  intro i
  have mem : Graph.ranks ν i.val ∈ alphabet ν.numLevels.val := by
    rw [← full_image ν]
    exact mem_image_of_mem _ i.property
  have eq : Graph.ranks ν i.val = Graph.ranks ω i.val :=
    (fixed_image α unitScale fixed _ mem).symm.trans (h _ i.property)
  simp only [Graph.ranks,dif_pos i.property] at eq
  exact_mod_cast eq

theorem Frame.cell (fr : Frame M td f x p) (h : td.RootValid G t) (hm : IsMatching G M)
    (fit : InjectiveOnBag td.bag f) :
    dense M p ∈ Graph.cells td M ∧ (dense M p).numLevels.val = x.2.length := by
  have same := dense_same M p
  rw [← ground_root h hm] at same
  obtain ⟨φ,rep,_⟩ := fr.relabel h.1 fit same
  let s := Graph.ranks (dense M p)
  have agree : Graph.Agrees M s := by
    intro u v he
    apply rep.paired u v _ he
    change s(u,v) ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 _ he
  have pass : Graph.Pass G M s := by
    unfold Graph.Pass
    rw [← h.2.2]
    obtain ⟨z,run⟩ := finite_run Graph.ends (Graph.data M s).weight (Graph.inputsAt M td)
    exact ⟨z,run,(original_safe M s td run).mp rep.safe⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _,agree,(Graph.full_iff h hm agree).mpr
    ((Graph.pass_iff hm agree).mp pass)⟩,?_⟩
  obtain ⟨ψ,_,m⟩ := fr
  rw [dense_size,← m,ground_root h hm]
  simp [mask,asc]

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.ground_root
#print axioms URMForestLift.Reduction.Cut.Census.dense_same
#print axioms URMForestLift.Reduction.Cut.Census.dense_size
#print axioms URMForestLift.Reduction.Cut.Census.alphabet_card
#print axioms URMForestLift.Reduction.Cut.Census.full_image
#print axioms URMForestLift.Reduction.Cut.Census.dense_unique
#print axioms URMForestLift.Reduction.Cut.Census.Frame.cell
