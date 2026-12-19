import MathProofs.ATSPCore.Board

/-! Removing the next letter erases one row and one column. A reset
happens precisely when that column is a sink. -/
noncomputable section
namespace ATSPCore.Packing
open Finset
open scoped Classical
variable {V I : Type} {D Q T : Finset V} {x s : V}
  {l : List (V × V)} {g f : V → V} {N : Network V I} {B : Finset (V × V)}

lemma Paths.congr (a : Paths N T B D Q l f) (eq : ∀ u ∈ D, g u = f u) :
    Paths N T B D Q l g := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro u h
    rw [eq u h]
    exact a.bij.into u h
  · intro u hu v hv e
    rw [eq _ hu,eq _ hv] at e
    exact a.bij.inj u hu v hv e
  · intro y hy
    obtain ⟨u,hu,e⟩ := a.bij.onto _ hy
    exact ⟨u,hu,(eq _ hu).trans e⟩
  · intro u hu
    rw [eq _ hu]
    exact a.allowed u hu
  · intro u hu
    obtain ⟨p,hp,r⟩ := a.root u hu
    exact ⟨p,hp,r.change eq⟩
  exact fun p hp t ht r => a.pair p hp t ht (r.change (fun u hu => (eq u hu).symm))

lemma peel (b : Board T D Q ((s,x)::l)) (a : Paths N T B D Q ((s,x)::l) g) :
    (g x ∈ T → Pair B s (g x)) ∧
    Paths N T B (D.erase x) (Q.erase (g x)) (advance T s (g x) l) g := by
  obtain ⟨hx,hn⟩ := b.start
  have first : Route D g x (g x) := .step .nil hx
  have tail (p) (hp : p ∈ l) : p ∈ advance T s (g x) l := by
    unfold advance
    split
    · exact hp
    exact List.mem_cons_of_mem _ hp
  refine ⟨fun ht => a.pair (s,x) (by simp) _ ht first,
    ⟨Bij_erase a.bij hx,fun u hu => a.allowed u (mem_erase.mp hu).2,?_,?_⟩⟩
  · intro u hu
    obtain ⟨nu,hm⟩ := mem_erase.mp hu
    obtain ⟨p,hp,r⟩ := a.root _ hm
    rcases List.mem_cons.mp hp with rfl|h
    · obtain ⟨q,_⟩ := (pop_route a.bij hn r).resolve_left nu
      have ng : g x ∉ T := by
        intro ht
        have e := q.stop (fun hg => b.outside _ (mem_erase.mp hg).2 ht)
        exact b.outside _ hm (e ▸ ht)
      exact ⟨(s,g x),by simp [advance,ng],q⟩
    exact ⟨p,tail _ h,(drop_route a.bij hn r (b.rest p h)).2⟩
  intro p hp t ht r
  unfold advance at hp
  split at hp
  · exact a.pair p (List.mem_cons_of_mem _ hp) t ht (grow_route r)
  rcases List.mem_cons.mp hp with rfl|h
  · exact a.pair (s,x) (by simp) t ht (first.trans (grow_route r))
  exact a.pair p (List.mem_cons_of_mem _ h) t ht (grow_route r)

lemma restore (b : Board T D Q ((s,x)::l)) (a : Bij g D Q)
    (ok : N.direct x (g x)) (pin : g x ∈ T → Pair B s (g x))
    (p : Paths N T B (D.erase x) (Q.erase (g x)) (advance T s (g x) l) g) :
    Paths N T B D Q ((s,x)::l) g := by
  obtain ⟨hx,hn⟩ := b.start
  have first : Route D g x (g x) := .step .nil hx
  refine ⟨a,?_,?_,?_⟩
  · intro u hu
    by_cases e : u = x
    · exact e.symm ▸ ok
    exact p.allowed _ (mem_erase.mpr ⟨e,hu⟩)
  · intro u hu
    by_cases e : u = x
    · subst u
      exact ⟨(s,x),by simp,.nil⟩
    obtain ⟨q,hq,r⟩ := p.root u (mem_erase.mpr ⟨e,hu⟩)
    unfold advance at hq
    split at hq
    · exact ⟨q,List.mem_cons_of_mem _ hq,grow_route r⟩
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨(s,x),by simp,first.trans (grow_route r)⟩
    exact ⟨q,List.mem_cons_of_mem _ h,grow_route r⟩
  intro q hq t ht r
  rcases List.mem_cons.mp hq with rfl|h
  · obtain ⟨r',_⟩ := (pop_route a hn r).resolve_left (ne_of_mem_of_not_mem ht (b.outside _ hx))
    by_cases hs : g x ∈ T
    · have e := r'.stop (fun h => b.outside _ (mem_erase.mp h).2 hs)
      exact e ▸ pin hs
    exact p.pair (s,g x) (by simp [advance,hs]) t ht r'
  have hm : q ∈ advance T s (g x) l := by
    unfold advance
    split
    · exact h
    exact List.mem_cons_of_mem _ h
  exact p.pair q hm t ht (drop_route a hn r (b.rest q h)).2

/-- A free head in a finite injection cannot flow into a cycle. -/
lemma finish (a : Bij g D Q) (hx : x ∈ D) (hn : x ∉ Q) :
    ∃ t ∈ Q, t ∉ D ∧ Route D g x t := by
  by_contra! bad
  let H := D.filter (Route D g x)
  have sub : H.image g ⊆ H.erase x := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hd,r⟩ := mem_filter.mp hv
    have hq := a.into _ hd
    have he := r.step hd
    have hm : g v ∈ D := by
      by_contra ht
      exact bad _ hq ht he
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hq hn,mem_filter.mpr ⟨hm,he⟩⟩
  have lt := card_erase_lt_of_mem (show x ∈ H from mem_filter.mpr ⟨hx,.nil⟩)
  have le := card_le_card sub
  rw [card_image_of_injOn (fun u hu v hv => a.inj _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1)] at le
  exact lt.not_ge le

end ATSPCore.Packing
