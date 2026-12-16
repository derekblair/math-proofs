import MathProofs.RankC4.Search

/-! The input adjacency lists are used directly as the bipartite double
cover. Opposite pairs determine a cycle even when chords are present. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {V : Type} (G : Adj V V)

structure Simple : Prop where
  loopless : ∀ i, i ∉ G i
  symm : ∀ i j, j ∈ G i → i ∈ G j

/-- In cyclic order a, b, c, d. -/
def Cycle (q : Box V V) : Prop :=
  let a := q.1.1
  let b := q.2.1
  let c := q.1.2
  let d := q.2.2
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  b ∈ G a ∧ c ∈ G b ∧ d ∈ G c ∧ a ∈ G d

theorem projects (h : Simple G) (q : Box V V) : Valid G q ↔ Cycle G q := by
  rcases q with ⟨⟨a,c⟩,b,d⟩
  have ne (x y : V) (hy : y ∈ G x) : x ≠ y := by
    rintro rfl
    exact h.loopless _ hy
  constructor
  · rintro ⟨ac,bd,ab,cb,ad,cd⟩
    exact ⟨ne _ _ ab,ac,ne _ _ ad,(ne _ _ cb).symm,bd,ne _ _ cd,
      ab,h.symm _ _ cb,cd,h.symm _ _ ad⟩
  · rintro ⟨_,ac,_,_,bd,_,ab,bc,cd,da⟩
    exact ⟨ac,bd,ab,h.symm _ _ bc,h.symm _ _ da,cd⟩

variable [Fintype V] [LinearOrder V]

/-- The least vertex starts the cycle. The smaller of its two neighbours
comes next. This fixes rotations and reversal without excluding chords. -/
def cycles : Finset (Box V V) :=
  univ.filter fun q => Cycle G q ∧ q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ q.1.1 < q.2.1

lemma cycles_eq (h : Simple G) :
    cycles G = (rectangles G).filter fun q => q.1.1 < q.2.1 := by
  ext q
  simp [cycles, projects G h, and_assoc]

lemma swap_closed (h : Simple G) (q : Box V V) (hq : q ∈ rectangles G) :
    q.swap ∈ rectangles G := by
  obtain ⟨⟨⟨ac,bd,ab,cb,ad,cd⟩,hac⟩,hbd⟩ := (mem_rectangles G q).mp hq
  exact (mem_rectangles G _).mpr ⟨⟨⟨bd,ac,h.symm _ _ ab,h.symm _ _ ad,
    h.symm _ _ cb,h.symm _ _ cd⟩,hbd⟩,hac⟩

lemma shores_ne (h : Simple G) (q : Box V V) (hq : q ∈ rectangles G) :
    q.1.1 ≠ q.2.1 := ((projects G h q).mp ((mem_rectangles G q).mp hq).1.1).1

theorem double_cover (h : Simple G) : (rectangles G).card = 2 * (cycles G).card := by
  rw [cycles_eq G h]
  exact halve (rectangles G) Prod.swap (fun q => q.1.1) (fun _ => rfl)
    (swap_closed G h) (shores_ne G h)

def project (q : Box V V) := if q.1.1 < q.2.1 then q else q.swap

lemma project_mem (h : Simple G) (q : Box V V) (hq : q ∈ rectangles G) :
    project q ∈ cycles G := by
  rw [cycles_eq G h, project]
  split
  next e => exact mem_filter.mpr ⟨hq,e⟩
  next e => exact mem_filter.mpr ⟨swap_closed G h q hq,
    lt_of_le_of_ne (le_of_not_gt e) (shores_ne G h q hq).symm⟩

def undirected (K : Type) [Field K] [Fintype K] (G : Adj V V) :=
  let r := answer K G
  (r.1 / 2, r.2.map project)

theorem undirected_correct (K : Type) [Field K] [Fintype K] (h : Simple G) :
    Reports (cycles G) (undirected K G) := by
  obtain ⟨hc,hn,hw⟩ := correct G K
  have hd := double_cover G h
  refine ⟨?_,?_,?_⟩
  · change (answer K G).1 / 2 = _
    omega
  · simp only [undirected, Option.map_eq_none_iff, hn, ← card_eq_zero]
    omega
  · intro q hq
    obtain ⟨w,he,rfl⟩ := Option.map_eq_some_iff.mp hq
    exact project_mem G h w (hw w he)

end RankC4
