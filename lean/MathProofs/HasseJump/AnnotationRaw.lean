import MathProofs.HasseJump.AnnotationLayers

/-! # Finite witnesses for all the base questions

Keep the two projections of distinct vertices, even if the colours agree.
The two arc fields may have loops. Only the semantics uses predicates on
the palette. Marked palettes will carry Boolean coordinates in the data.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

structure Raw (K : Type) where
  used : Finset K
  apart : Finset (K × K)
  arcs : Finset (K × K)
  chosen : Finset (K × K)
  deriving DecidableEq

namespace Raw
variable {K L I J : Type}

def edges (s : Raw K) (b : Bool) := if b then s.chosen else s.arcs

def hit (a : Finset (K × K)) (p q : K → Prop) : Prop :=
  ∃ x ∈ a, p x.1 ∧ q x.2

def read (e : K → I) (s : Raw K) : Base I :=
  (fun p => ∃ i ∈ s.used, p (e i),
   fun p => hit s.apart (p ∘ e) (p ∘ e),
   fun b p q => hit (s.edges b) (p ∘ e) (q ∘ e))

def start : Option K → Raw K
  | none => ⟨∅,∅,∅,∅⟩
  | some i => ⟨{i},∅,∅,∅⟩

def mix [DecidableEq K] (s t : Raw K) : Raw K :=
  ⟨s.used ∪ t.used,
    (s.apart ∪ t.apart) ∪ ((s.used ×ˢ t.used) ∪ (t.used ×ˢ s.used)),
    s.arcs ∪ t.arcs,s.chosen ∪ t.chosen⟩

private theorem splitHit {a b c : Prop} :
    (a ∨ b) ∧ c ↔ (a ∧ c) ∨ (b ∧ c) := by tauto

private theorem hit_union [DecidableEq K] (a b : Finset (K × K)) (p q : K → Prop) :
    hit (a ∪ b) p q ↔ hit a p q ∨ hit b p q := by
  simp only [hit,mem_union,splitHit,exists_or]

private theorem hit_cross (a b : Finset K) (p q : K → Prop) :
    hit (a ×ˢ b) p q ↔ (∃ i ∈ a, p i) ∧ ∃ j ∈ b, q j := by
  constructor
  · rintro ⟨⟨i,j⟩,h,hi,hj⟩
    exact ⟨⟨i,(mem_product.mp h).1,hi⟩,j,(mem_product.mp h).2,hj⟩
  · rintro ⟨⟨i,hi,h⟩,j,hj,k⟩
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,h,k⟩

theorem read_mix [DecidableEq K] (e : K → I) (s t : Raw K) :
    read e (mix s t) = mergeBase (read e s) (read e t) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    simp only [read,mix,mergeBase,mem_union,splitHit,exists_or]
  · funext p
    simp only [read,mix,mergeBase,hit_union,hit_cross,Function.comp_apply]
    exact propext (by tauto)
  · funext b p q
    cases b <;> exact propext (hit_union _ _ _ _)

def relabel (f : K → L) (x : K × K) := (f x.1,f x.2)

def insertArcs [DecidableEq L] (f : K → L) (r : K → K → Bool)
    (a : Finset K) (z : Finset (K × K)) : Finset (L × L) :=
  z.image (relabel f) ∪
    ((a ×ˢ a).filter fun x => r x.1 x.2 = true).image (relabel f)

def remap [DecidableEq L] (f : K → L) (r : Bool → K → K → Bool) (s : Raw K) : Raw L :=
  ⟨s.used.image f,s.apart.image (relabel f),
    insertArcs f (r false) s.used s.arcs,insertArcs f (r true) s.used s.chosen⟩

private theorem hit_image [DecidableEq L] (f : K → L) (a : Finset (K × K)) (p q : L → Prop) :
    hit (a.image (relabel f)) p q ↔ hit a (p ∘ f) (q ∘ f) := by
  constructor
  · rintro ⟨z,h,hp,hq⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨x,hx,hp,hq⟩
  · rintro ⟨x,hx,hp,hq⟩
    exact ⟨_,mem_image_of_mem (relabel f) hx,hp,hq⟩

private theorem hit_insert [DecidableEq L] (f : K → L) (r : K → K → Bool)
    (a : Finset K) (z : Finset (K × K)) (p q : L → Prop) :
    hit (insertArcs f r a z) p q ↔ hit z (p ∘ f) (q ∘ f) ∨
      ∃ i ∈ a, p (f i) ∧ ∃ j ∈ a, q (f j) ∧ r i j = true := by
  rw [insertArcs,hit_union,hit_image,hit_image]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨i,j⟩,h,hi,hj⟩
    obtain ⟨m,t⟩ := mem_filter.mp h
    exact ⟨i,(mem_product.mp m).1,hi,j,(mem_product.mp m).2,hj,t⟩
  · rintro ⟨i,hi,u,j,hj,v,t⟩
    exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,t⟩,u,v⟩

theorem read_remap [DecidableEq L] (e : K → I) (d : L → J) (f : K → L)
    (r : Bool → K → K → Bool) (g : I → J) (a : Bool → I → I → Prop)
    (hf : ∀ i, d (f i) = g (e i)) (hr : ∀ b i j, r b i j = true ↔ a b (e i) (e j))
    (s : Raw K) : read d (remap f r s) = rewriteBase g a (read e s) := by
  have comp (p : J → Prop) : (p ∘ d) ∘ f = (p ∘ g) ∘ e := by
    funext i
    simp only [Function.comp_apply,hf]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    apply propext
    change (∃ i ∈ s.used.image f, p (d i)) ↔ ∃ i ∈ s.used, p (g (e i))
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨i,hi,hf i ▸ h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨_,mem_image_of_mem f hi,(hf i).symm ▸ h⟩
  · funext p
    simp only [read,remap,rewriteBase,hit_image,comp]
  · funext b p q
    have eq : (remap f r s).edges b = insertArcs f (r b) s.used (s.edges b) := by
      cases b <;> rfl
    simp only [read,rewriteBase,eq,hit_insert,comp,Function.comp_apply,hf,hr]

end Raw
end HasseJump.Clique.Verifier.Sparse
