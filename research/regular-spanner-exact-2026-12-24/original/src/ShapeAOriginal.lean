import ShapeANoHubEnd
import RegularSupportSaturation
open Finset Classical GraphClassRows WindowStructure
namespace ShapeANoHub
variable {n:ℕ}
theorem original_partner_counts {I:Type*} [DecidableEq I]
    (W K U L:Finset (Fin n)) (E:I→Finset (Fin n)) (col:Fin n→Option I)
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p r e:ℕ}
    (hd:1≤d) (hKW:K⊆W) (hUL:Disjoint U L) (hK:K=U∪L)
    (hU:U.card=d) (hL:L.card=p+r)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hE:∀ i,E i⊆univ\W)
    (hEcover:∀ x∉W,∃ i,x∈E i)
    (hQext:∀ v∈W,∀ i,∀ x∈E i,Q v x↔col v=some i)
    (hsize:∀ i,(E i).card+(W.filter (fun v=>col v=some i)).card=d+p)
    (hUcol:∀ x∈U,col x=none) (hLcol:∀ x∈L,∃ i,col x=some i)
    (hO:∀ i,((W\K).filter (fun v=>col v=some i)).card≤e)
    (hKclosed:∀ x∈K,∀ y∈W,A x y=true→y∈K) :
    (∀ x∈U,univ.filter (Q x)⊆K) ∧
    (∀ x∈U,(K.filter (fun y=>y≠x∧¬Q x y)).card=r) ∧
    (∀ x∈L,d≤(K.filter (fun y=>y≠x∧¬Q x y)).card+e) ∧
    (∀ x∈U,∀ y∈K,Q x y→stripNear A K x y) := by
  have hUr:U⊆K:=by rw [hK]; exact subset_union_left
  have hLr:L⊆K:=by rw [hK]; exact subset_union_right
  have hcardK:K.card=d+p+r:=by rw [hK,card_union_of_disjoint hUL,hU,hL]; omega
  have hUQW:∀ x∈U,∀ y,Q x y→y∈W:=by
    intro x hx y hq
    by_contra hy
    obtain ⟨i,hi⟩:=hEcover y hy
    have hh:col x=some i:=(hQext x (hKW (hUr hx)) i y hi).mp hq
    rw [hUcol x hx] at hh
    contradiction
  have hUQK:∀ x∈U,∀ y,Q x y→y∈K:=by
    intro x hx y hq
    have hyW:=hUQW x hx y hq
    rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
    · exact he ▸ hUr hx
    · exact hKclosed x (hUr hx) y hyW he
    · have hzW:=hUQW x hx z (hAQ x z hxz)
      have hzK:=hKclosed x (hUr hx) z hzW hxz
      exact hKclosed z hzK y hyW hzy
  have hQsub:∀ x∈U,univ.filter (Q x)⊆K:=by
    intro x hx y hy
    exact hUQK x hx y (mem_filter.mp hy).2
  have hsplit:∀ x∈K,(K.filter (fun y=>y≠x∧¬Q x y)).card+(K.filter (Q x)).card+1=K.card:=by
    intro x hx
    have heq:(K.filter (fun y=>y≠x∧¬Q x y))∪(K.filter (Q x))=K.erase x:=by
      ext y
      simp only [mem_union,mem_filter,mem_erase]
      by_cases h:y=x
      · subst y; simp [hQloop]
      · simp [h]; tauto
    have hdj:Disjoint (K.filter (fun y=>y≠x∧¬Q x y)) (K.filter (Q x)):=by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact (mem_filter.mp hy).2.2 (mem_filter.mp hy').2
    have hh:=congrArg Finset.card heq
    rw [card_union_of_disjoint hdj,card_erase_of_mem hx] at hh
    have hpos:=card_pos.mpr ⟨x,hx⟩
    omega
  refine ⟨hQsub,?_,?_,?_⟩
  · intro x hx
    have heq:K.filter (Q x)=univ.filter (Q x):=by
      ext y; simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h=>h.2,fun h=>⟨hUQK x hx y h,h⟩⟩
    have hh:=hsplit x (hUr hx)
    rw [heq,hQdeg,hcardK] at hh
    omega
  · intro x hx
    obtain ⟨i,hi⟩:=hLcol x hx
    have hQEi:E i⊆univ.filter (Q x):=by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(hQext x (hKW (hLr hx)) i y hy).mpr hi⟩
    have hdis:Disjoint (E i) (K.filter (Q x)):=by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact (mem_sdiff.mp (hE i hy)).2 (hKW (mem_filter.mp hy').1)
    have hQsub:E i∪K.filter (Q x)⊆univ.filter (Q x):=by
      intro y hy
      rcases mem_union.mp hy with hy|hy
      · exact hQEi hy
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    have hbound:=card_le_card hQsub
    rw [card_union_of_disjoint hdis,hQdeg] at hbound
    have hcolsub:W.filter (fun v=>col v=some i)⊆L∪((W\K).filter (fun v=>col v=some i)):=by
      intro y hy
      obtain ⟨hyW,hycol⟩:=mem_filter.mp hy
      by_cases hyK:y∈K
      · rw [hK,mem_union] at hyK
        rcases hyK with hu|hl
        · rw [hUcol y hu] at hycol; contradiction
        · exact mem_union_left _ hl
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW,hyK⟩,hycol⟩)
    have hcolc:=card_le_card hcolsub
    have hcu:=card_union_le (s:=L) (t:=((W\K).filter (fun v=>col v=some i)))
    rw [hL] at hcu
    have hsizei:=hsize i
    have hoc:=hO i
    have hh:=hsplit x (hLr hx)
    rw [hcardK] at hh
    omega
  · intro x hx y hy hq
    rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨z,hUQK x hx z (hAQ x z hxz),hxz,hzy⟩)
#print axioms original_partner_counts
end ShapeANoHub
