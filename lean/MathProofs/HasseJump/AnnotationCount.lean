import MathProofs.HasseJump.AnnotationTable

/-! # From table multiplicities to distinct selections

Each summand reaching the root represents a word. Projection to words
is injective on rows and answering the questions is injective on feasible
selections. Equality of the two images identifies the counts.
-/

namespace HasseJump.Clique.Verifier.Counter
open Finset
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq K] [Fintype K]

def count (ks : List K) (t : Term V K) (p : List Bool) (j : ℕ) : ℕ :=
  let b := table ks t
  (b.query p).eval fun x =>
    if p.length ≤ b.width ∧ Script.Pass x.1 ∧ x.2 = j then 1 else 0

def hits (ks : List K) (t : Term V K) (p : List Bool) (j : ℕ) :=
  (rows ks t).filter fun x => p <+: x.1 ∧ Script.Pass x.2.1 ∧ x.2.2 = j

variable {ks : List K} {t : Term V K}

theorem count_words (all : ∀ i, i ∈ ks) (t : Term V K) (p : List Bool) (j : ℕ) :
    count ks t p j = ((hits ks t p j).image Prod.fst).card := by
  have h := table_correct all t
  have inj : Set.InjOn Prod.fst ↑(hits ks t p j) :=
    fun _ hx _ hy e => h.unique (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  have ones : (hits ks t p j).card = ∑ _x ∈ hits ks t p j, (1 : ℕ) := by
    rw [sum_const,smul_eq_mul,mul_one]
  rw [card_image_of_injOn inj,ones,hits,sum_filter]
  simp only [count,h.eval]
  apply sum_congr rfl
  intro x hx
  simp only [← agrees_prefix,h.len x hx]
  by_cases a : agrees p x.1
  · simp [a]
  · simp [a]

variable [DecidableEq V] [Fintype V]
  {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

def family (ks : List K) (t : Term V K) (lt : V → V → Prop) [DecidableRel lt]
    (p : List Bool) (j : ℕ) :=
  univ.filter fun S => Feasible (coversB lt) S ∧ p <+: answers ks t S ∧ cardRel S = j

theorem hit_image (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ks : List K) (p : List Bool) (j : ℕ) :
    (hits ks t p j).image Prod.fst = (family ks t lt p j).image (answers ks t) := by
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨mem,pre,pass,size⟩ := mem_filter.mp hx
    obtain ⟨u,X,f,s,parse,rfl⟩ := mem_entry mem
    obtain ⟨S,inside⟩ := parse.selection term
    obtain ⟨legal,flags,ok⟩ := (parse.pass_named term reach inside).mp pass
    have word := parse.read term.1 ok legal inside flags
    have len := parse.tails_eq term ok inside flags
    refine mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,ok,?_,len.symm.trans size⟩,word.symm⟩
    rw [← word]
    exact pre
  · intro hw
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hw
    obtain ⟨ok,pre,size⟩ := (mem_filter.mp hs).2
    obtain ⟨X,f,s,parse,legal,inside,flags⟩ := write ks term.context (covers_arc reach)
      (fun x y e => (reach x y).mpr (.single e)) ok
    have pass := (parse.pass_named term reach inside).mpr ⟨legal,flags,ok⟩
    have len := parse.tails_eq term ok inside flags
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨entry_mem parse,pre,pass,len.trans size⟩,rfl⟩

theorem count_eq (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (p : List Bool) (j : ℕ) :
    count ks t p j = (family ks t lt p j).card := by
  rw [count_words all,hit_image term reach]
  apply card_image_of_injOn
  intro S hs T ht e
  exact answers_inj term reach all (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1 e

end
end HasseJump.Clique.Verifier.Counter
