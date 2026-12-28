import MathProofs.HasseJump.BagAtomLocalReach

/-! # Inseparable supersets of a boundary

If at least one member survives every clique deletion, all
inseparable extensions of the boundary can use the same cover.
Otherwise the boundary itself lies in a clique. Any incident
cover then misses at most one boundary vertex.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param Finset

variable {P : Poset} {B C E U : Finset (Fin P.code.N)}

def Survives (P : Poset) (B : Finset (Fin P.code.N)) : Prop :=
  ∀ c ∈ cuts P, ∃ x ∈ B, x.val ∉ c

def Tight (P : Poset) (B C : Finset (Fin P.code.N)) : Prop :=
  Covers P B C ∧ (Survives P B → ∀ U, Together P U → B ⊆ U → Covers P U C)

def Almost {n : ℕ} (B C : Finset (Fin n)) : Prop :=
  ∀ x ∈ B, x ∉ C → ∀ y ∈ B, y ∉ C → x = y

def Ready (P : Poset) (B : Finset (Fin P.code.N)) : Prop :=
  Together P B ∧ ∃ C, C.card ≤ number P ∧ Tight P B C ∧ Almost B C

theorem tight_exists (h : Together P B) :
    ∃ C, C.card ≤ number P ∧ Tight P B C := by
  classical
  by_cases live : Survives P B
  · let H := univ.filter fun x => Together P (insert x B)
    have sub (U) (area : Together P U) (inc : B ⊆ U) : U ⊆ H := by
      intro x mx
      exact mem_filter.mpr ⟨mem_univ _,area.subset (insert_subset mx inc)⟩
    have joint : Together P H := by
      intro c hc
      obtain ⟨a,ma,na⟩ := live c hc
      have step (x) (mx : x ∈ H) (nx : x.val ∉ c) :=
        (mem_filter.mp mx).2 c hc x (mem_insert_self _ _) nx a (mem_insert_of_mem ma) na
      exact fun x mx nx y my ny => (step x mx nx).trans (step y my ny).symm
    obtain ⟨C,cover,sz⟩ := spec P H joint
    have all (U) (area : Together P U) (inc : B ⊆ U) : Covers P U C :=
      fun x mx => cover x (sub U area inc mx)
    exact ⟨C,sz,all B h (Subset.refl _),fun _ => all⟩
  obtain ⟨C,cover,sz⟩ := spec P B h
  exact ⟨C,sz,cover,fun s => (live s).elim⟩

theorem restrict_tight (h : Together P B) (cov : Tight P B C) (sub : E ⊆ B)
    : Tight P E C := by
  refine ⟨fun x mx => cov.1 x (sub mx),?_⟩
  intro live V v ev
  have joint : Together P (B ∪ V) := by
    intro c hc
    obtain ⟨a,ma,na⟩ := live c hc
    have step (x) (mx : x ∈ B ∪ V) (nx : x.val ∉ c) :
        Slices.label P c x.val = Slices.label P c a.val := by
      rcases mem_union.mp mx with b | z
      · exact h c hc x b nx a (sub ma) na
      exact v c hc x z nx a (ev ma) na
    exact fun x mx nx y my ny => (step x mx nx).trans (step y my ny).symm
  have up : Survives P B := by
    intro c hc
    obtain ⟨a,ma,na⟩ := live c hc
    exact ⟨a,sub ma,na⟩
  exact fun x mx => cov.2 up _ joint subset_union_left x (mem_union_right _ mx)

theorem miss_one (dead : ¬ Survives P E) (h : Covers P E C) : Almost E C := by
  unfold Survives at dead
  push Not at dead
  obtain ⟨c,hc,all⟩ := dead
  intro x mx nx y my ny
  by_contra ne
  exact ny ((h x mx y (cut_edge P hc (all x mx) (all y my) ne)).resolve_left nx)

theorem Ready.small (ok : Ready P B) : B.card ≤ number P + 1 := by
  obtain ⟨_,C,sz,_,one⟩ := ok
  by_cases h : B ⊆ C
  · exact (card_le_card h).trans (sz.trans (Nat.le_succ _))
  have hit : ∃ x ∈ B, x ∉ C := by
    by_contra! all
    exact h (fun _ m => all _ m)
  obtain ⟨x,mx,nx⟩ := hit
  have sub : B ⊆ insert x C := by
    intro y my
    by_cases m : y ∈ C
    · exact mem_insert_of_mem m
    exact mem_insert.mpr (.inl (one y my m x mx nx))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ sz))

theorem prepare (ok : Ready P B) (eb : E ⊆ B) (eu : E ⊆ U) (joint : Together P U) :
    ∃ C, C.card ≤ number P ∧ Tight P U C ∧ Almost E C := by
  by_cases live : Survives P E
  · obtain ⟨h,C,sz,cov,one⟩ := ok
    have small := restrict_tight h cov eb
    exact ⟨C,sz,⟨small.2 live _ joint eu,fun _ V v uv => small.2 live _ v (eu.trans uv)⟩,
      fun x mx nx y my ny => one x (eb mx) nx y (eb my) ny⟩
  obtain ⟨C,sz,cov⟩ := tight_exists joint
  exact ⟨C,sz,cov,miss_one live (fun x mx => cov.1 x (eu mx))⟩

end HasseJump.Frontier.Exact.Atoms.Incident
