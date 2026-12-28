import MathProofs.HasseJump.ExpressionCutNames
import MathProofs.HasseJump.ExpressionCutSeparate

/-! # Linking the two children using only their external rows -/

namespace HasseJump.Clique.Search.Cuts
open Finset Term

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {G : V → V → Prop} [DecidableRel G] {A B : Finset V} {c : V → K}

/-- Names for the two children before the links. -/
structure Banks (G : V → V → Prop) [DecidableRel G] (A B : Finset V) (c : V → K) : Prop where
  left : Names G A c
  right : Names G B c
  apart : ∀ x ∈ A, ∀ y ∈ B, c x ≠ c y

theorem Banks.swap (h : Banks G A B c) : Banks G B A c :=
  ⟨h.right,h.left,fun x hx y hy => (h.apart y hy x hx).symm⟩

theorem Banks.coarsen (h : Banks G A B c) {g : V → K} (goal : Names G (A ∪ B) g) :
    ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, c x = c y → g x = g y := by
  intro x hx y hy e
  apply (goal x hx y hy).mpr
  rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
  · exact forget G subset_union_left ((h.left x a y b).mp e)
  · exact (h.apart x a y b e).elim
  · exact (h.apart y b x a e.symm).elim
  · exact forget G subset_union_right ((h.right x a y b).mp e)

theorem Banks.rotate (h : Banks G A B c) (σ : Equiv.Perm K) :
    Banks G A B (σ ∘ c) :=
  ⟨fun x hx y hy => σ.injective.eq_iff.trans (h.left x hx y hy),
   fun x hx y hy => σ.injective.eq_iff.trans (h.right x hx y hy),
   fun x hx y hy => σ.injective.ne (h.apart x hx y hy)⟩

def Contact (G : V → V → Prop) (A B : Finset V) (c : V → K) (i j : K) :=
  ∃ x ∈ A, ∃ y ∈ B, c x = i ∧ c y = j ∧ G x y

theorem Banks.contact (h : Banks G A B c) (sep : Disjoint A B)
    {x y : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) :
    Contact G A B c (c x) (c y) ↔ x ∈ A ∧ y ∈ B ∧ G x y := by
  constructor
  · rintro ⟨a,ha,b,hb,e,f,ab⟩
    have u := (mem_union.mp hx).resolve_right fun m => h.apart a ha x m e
    have v := (mem_union.mp hy).resolve_left fun m => h.apart y m b hb f.symm
    have t := (same G).mp ((h.left a ha x u).mp e) b (disjoint_left.mp sep.symm hb)
    have z := (same G).mp ((h.right b hb y v).mp f) x (disjoint_left.mp sep u)
    exact ⟨u,v,z.2.mp (t.1.mp ab)⟩
  · rintro ⟨u,v,e⟩
    exact ⟨x,u,y,v,rfl,rfl,e⟩

theorem Banks.rectangle [Fintype K] (h : Banks G A B c) (sep : Disjoint A B) :
    ∃ ps : List (K × K), (∀ p ∈ ps, p.1 ≠ p.2) ∧ ps.length ≤ Fintype.card K * Fintype.card K ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B,
        (c x,c y) ∈ ps ↔ (x ∈ A ∧ y ∈ B ∧ G x y) ∨ (x ∈ B ∧ y ∈ A ∧ G x y) := by
  classical
  let s := univ.filter fun p : K × K =>
    Contact G A B c p.1 p.2 ∨ Contact G B A c p.1 p.2
  have mem (i j) : (i,j) ∈ s.toList ↔ Contact G A B c i j ∨ Contact G B A c i j := by
    simp [s]
  refine ⟨s.toList,?_,?_,?_⟩
  · rintro ⟨i,j⟩ hp
    rcases (mem i j).mp hp with ⟨x,hx,y,hy,rfl,rfl,_⟩ | ⟨x,hx,y,hy,rfl,rfl,_⟩
    · exact h.apart x hx y hy
    · exact h.swap.apart x hx y hy
  · simpa only [length_toList,Fintype.card_prod] using card_le_univ s
  · intro x hx y hy
    rw [mem,h.contact sep hx hy,h.swap.contact sep.symm
      (show x ∈ B ∪ A by rwa [union_comm]) (show y ∈ B ∪ A by rwa [union_comm])]

end HasseJump.Clique.Search.Cuts
