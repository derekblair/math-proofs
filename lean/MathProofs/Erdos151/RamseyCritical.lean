import MathProofs.Erdos151.RamseyCover

/-! An inclusion-minimal residual has a checkable witness for every
edge, even at the lower endpoint of the edge range. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

/-- Every edge is the sole edge on some set of nine vertices. -/
def Critical (X : Fin q → Finset (Fin q)) : Prop :=
  ∀ u v, v ∈ X u → ∃ I : Finset (Fin q), I.card = 9 ∧ u ∈ I ∧ v ∈ I ∧
    ∀ x ∈ I, ∀ y ∈ I, y ∈ X x → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def ResidualGraph.graph {a b : ℕ} {X : Fin q → Finset (Fin q)}
    (r : ResidualGraph a b X) :
    SimpleGraph (Fin q) where
  Adj x y := y ∈ X x
  symm := ⟨fun x y e => (r.edge x y e).1⟩
  loopless := ⟨r.loopless⟩

theorem ResidualGraph.mass_eq {a b : ℕ} {X : Fin q → Finset (Fin q)}
    (r : ResidualGraph a b X) : mass r.graph univ = ∑ i, (X i).card := by
  have point (x) : neighborsIn r.graph univ x = X x := by
    ext y
    rw [mem_neighbors]
    exact ⟨And.right,fun e => ⟨mem_univ _,e⟩⟩
  unfold mass
  simp only [point]

theorem ResidualGraph.floor {a b : ℕ} {X : Fin q → Finset (Fin q)}
    (r : ResidualGraph a b X) : ResidualGraph (edgeFloor 8 q) b X := by
  have h : Thin r.graph univ 8 := by
    constructor
    · intro x y z _ _ _ xy xz yz
      exact disjoint_left.mp (r.edge x y xy).2 xz yz
    · intro I _ ind
      exact r.cap I (fun _ m => disjoint_left.mpr fun _ n e => ind m n e)
  have lb := (edge_bounds 8 (by decide) h).2
  rw [r.mass_eq,card_univ,Fintype.card_fin] at lb
  exact ⟨r.loopless,r.edge,lb,r.upper,r.cap⟩

theorem minimal_critical {b : ℕ} {X : Fin q → Finset (Fin q)} :
    Minimal (ResidualGraph (edgeFloor 8 q) b) X ↔
      ResidualGraph (edgeFloor 8 q) b X ∧ Critical X := by
  constructor
  · rintro ⟨r,small⟩
    refine ⟨r,?_⟩
    intro u v e
    let Y := fun x => (X x).filter fun y => ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
    have s : Y ≤ X := fun _ => filter_subset _ _
    have bad : ¬ ∀ I : Finset (Fin q), (∀ x ∈ I, Disjoint I (Y x)) → I.card ≤ 8 := by
      intro cap
      have good : ResidualGraph 0 b Y := by
        refine ⟨fun x m => r.loopless x (s x m),?_,Nat.zero_le _,
          (sum_le_sum (fun x _ => card_le_card (s x))).trans r.upper,cap⟩
        intro x y m
        obtain ⟨xy,no⟩ := mem_filter.mp m
        obtain ⟨yx,dis⟩ := r.edge x y xy
        refine ⟨mem_filter.mpr ⟨yx,?_⟩,dis.mono (s x) (s y)⟩
        rintro (⟨a,b⟩|⟨a,b⟩)
        · exact no (.inr ⟨b,a⟩)
        · exact no (.inl ⟨b,a⟩)
      have mem := small good.floor s u e
      exact (mem_filter.mp mem).2 (.inl ⟨rfl,rfl⟩)
    push Not at bad
    obtain ⟨J,ind,large⟩ := bad
    obtain ⟨I,i,n⟩ := exists_subset_card_eq (show 9 ≤ J.card by omega)
    have only (x) (m : x ∈ I) (y) (t : y ∈ I) (a : y ∈ X x) :
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      by_contra miss
      exact disjoint_left.mp (ind x (i m)) (i t) (mem_filter.mpr ⟨a,miss⟩)
    have both : u ∈ I ∧ v ∈ I := by
      by_contra no
      have cap := r.cap I (by
        intro x m
        apply disjoint_left.mpr
        intro y t a
        rcases only x m y t a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact no ⟨m,t⟩
        · exact no ⟨t,m⟩)
      omega
    exact ⟨I,n,both.1,both.2,only⟩
  · rintro ⟨r,c⟩
    refine ⟨r,?_⟩
    intro Y t s u v e
    obtain ⟨I,n,_,_,only⟩ := c u v e
    by_contra no
    have cap := t.cap I (by
      intro x m
      apply disjoint_left.mpr
      intro y a b
      rcases only x m y a (s x b) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact no b
      · exact no (t.edge _ _ b).1)
    omega

end Erdos151
