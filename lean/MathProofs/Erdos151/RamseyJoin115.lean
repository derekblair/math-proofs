import MathProofs.Erdos151.RamseyPocket113

/-! Test a list of joined pocket graphs before the cap-seven test.
The matrix bit at 26*i+j is the ordered edge ij. Many different joins
can use the same forbidden eight, checked once against a common mask. -/
open Finset
namespace Erdos151.Join115
open ActiveCuts.RowMasks Pocket113

structure Batch where
  points : List ℕ
  square : ℕ
  graphs : List ℕ

def Batch.check (b : Batch) :=
  decide (b.points.toFinset.card = 8) &&
    (b.points.all fun i => decide (i < 26) &&
      b.points.all fun j => b.square.testBit (26*i+j)) &&
    b.graphs.all fun g => g &&& b.square == 0

structure Survivor where
  graph : ℕ
  index : ℕ
  order : List ℕ

def target (s : Survivor) := entries.getD s.index ([],0,[])

def Survivor.check (s : Survivor) :=
  let t := (target s).1
  let p := fun i => s.order.getD i 0
  decide (s.index < entries.length ∧ t.length = 26) &&
    (List.range t.length).all fun i => decide (p i < 26) &&
      (List.range t.length).all fun j => decide (p i = p j → i = j) &&
        ((t.getD i 0).testBit j == s.graph.testBit (26*p i+p j))

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {g : ℕ} {f : ℕ → V}

structure Matrix (G : SimpleGraph V) (S : Finset V) (g : ℕ) (f : ℕ → V) : Prop where
  point : ∀ i < 26, f i ∈ S
  inj : ∀ i < 26, ∀ j < 26, f i = f j → i = j
  edge : ∀ i < 26, ∀ j < 26, g.testBit (26*i+j) = true ↔ G.Adj (f i) (f j)

noncomputable section
open scoped Classical

theorem exclude (h : Thin G S 7) (r : Matrix G S g f)
    {b : Batch} (ok : b.check = true) (m : g ∈ b.graphs) : False := by
  obtain ⟨pre,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,yes⟩ := Bool.and_eq_true_iff.mp pre
  have n : b.points.toFinset.card = 8 := of_decide_eq_true size
  have data (i) (a : i ∈ b.points.toFinset) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes i (List.mem_toFinset.mp a))
  have lt (i) (a : i ∈ b.points.toFinset) : i < 26 := of_decide_eq_true (data i a).1
  have inj : Set.InjOn f ↑b.points.toFinset :=
    fun i a j c => r.inj i (lt i a) j (lt j c)
  have zero : g &&& b.square = 0 := eq_of_beq (List.all_eq_true.mp all _ m)
  have cap := h.cap (b.points.toFinset.image f)
    (image_subset_iff.mpr fun i a => r.point i (lt i a)) (by
      intro x y u v e
      obtain ⟨i,a,rfl⟩ := mem_image.mp u
      obtain ⟨j,c,rfl⟩ := mem_image.mp v
      have hit : (g &&& b.square).testBit (26*i+j) = true := by
        rw [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨(r.edge i (lt i a) j (lt j c)).mpr e,
          List.all_eq_true.mp (data i a).2 j (List.mem_toFinset.mp c)⟩
      simp [zero] at hit)
  rw [card_image_of_injOn inj,n] at cap
  omega

theorem relabel (n : S.card = 26) {s : Survivor} (r : Matrix G S s.graph f)
    (ok : s.check = true) : ∃ t ∈ entries, ∃ u, Layout G S t.1 u := by
  let p := fun i => s.order.getD i 0
  let t := (target s).1
  obtain ⟨sz,test⟩ := Bool.and_eq_true_iff.mp ok
  have size : s.index < entries.length ∧ t.length = 26 := of_decide_eq_true sz
  have member : target s ∈ entries := by
    rw [target,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem size.1,Option.getD_some]
    exact List.getElem_mem _
  have data (i) (a : i < t.length) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp test i (List.mem_range.mpr a))
  have lt (i) (a : i < t.length) : p i < 26 := of_decide_eq_true (data i a).1
  have pair (i) (a : i < t.length) (j) (b : j < t.length) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (data i a).2 j (List.mem_range.mpr b))
  have point (i) (a : i < t.length) := r.point (p i) (lt i a)
  have inj (i) (a : i < t.length) (j) (b : j < t.length)
      (eq : f (p i) = f (p j)) : i = j :=
    (of_decide_eq_true (pair i a j b).1) (r.inj _ (lt i a) _ (lt j b) eq)
  refine ⟨target s,member,fun i => f (p i),point,?_,inj,?_⟩
  · have sub : (range t.length).image (fun i => f (p i)) ⊆ S :=
      image_subset_iff.mpr fun i a => point i (mem_range.mp a)
    have same := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injOn (fun i a j b => inj i (mem_range.mp a) j (mem_range.mp b)),
        card_range,n,size.2])
    intro x m
    obtain ⟨i,a,e⟩ := mem_image.mp (same.symm ▸ m : x ∈ (range t.length).image (fun i => f (p i)))
    exact ⟨i,mem_range.mp a,e⟩
  intro i a j b
  rw [eq_of_beq (pair i a j b).2]
  exact r.edge _ (lt i a) _ (lt j b)

def pool (bs : List Batch) (ss : List Survivor) :=
  bs.flatMap Batch.graphs ++ ss.map Survivor.graph

theorem resolve {bs : List Batch} {ss : List Survivor}
    (bad : bs.all Batch.check = true) (good : ss.all Survivor.check = true)
    (h : Thin G S 7) (n : S.card = 26) (m : g ∈ pool bs ss) (r : Matrix G S g f) :
    ∃ t ∈ entries, ∃ u, Layout G S t.1 u := by
  rcases List.mem_append.mp m with neg|pos
  · obtain ⟨b,i,a⟩ := List.mem_flatMap.mp neg
    exact (exclude h r (List.all_eq_true.mp bad _ i) a).elim
  obtain ⟨s,i,rfl⟩ := List.mem_map.mp pos
  exact relabel n r (List.all_eq_true.mp good _ i)

end
end Erdos151.Join115
