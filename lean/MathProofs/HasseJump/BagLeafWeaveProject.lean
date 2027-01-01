import MathProofs.HasseJump.BagLeafWeaveBranch

/-! # Local completeness against the projections of one candidate -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {c : Config n} {g : GuideTree n} {f h z : Area n → ℕ}

theorem responds (sym : ∀ x y, c.graph x y = c.graph y x)
    (first : c.first ⊆ c.localBag) (second : c.second ⊆ c.localBag)
    (out : c.outgoing ⊆ c.localBag) (valid : Valid c.graph univ g)
    (room : ∀ B ∈ g.bags, Room c (B ∩ c.localBag) (f B) (h B) (z B)) :
    Responds c f h z g := by
  induction g with
  | tip W =>
    intro p q mp mq
    rw [profile] at mp mq
    have fp := mp.top
    have fq := mq.top
    refine join_twigs (room W (mem_singleton_self _)) inter_subset_right
      (L := ∅) (R := ∅) (by simp [GuideTree.names,GuideTree.bag]) (by simp)
      ?_ ?_ (twig_blank c (empty_subset _)) (twig_blank c (empty_subset _))
      (stop_matches mp) (stop_matches mq) (profile_padded _ _ _) ?_
    · rw [restrict_mask _ first]
      exact fp
    · rw [restrict_mask _ second]
      exact fq
    rw [restrict_mask _ out]
    exact .refl _
  | fork W l r il ir =>
    have top := room W (mem_insert_self _ _)
    have w := at_position first second out valid
      (f := f) (h := h) (z := z) top
    obtain ⟨_,vl,vr,al,ar,both⟩ := (valid_fork sym).mp valid
    have rl := il vl fun _ m => room _ (mem_insert_of_mem (mem_union_left _ m))
    have rr := ir vr fun _ m => room _ (mem_insert_of_mem (mem_union_right _ m))
    intro p q mp mq
    refine align_position w ?_ mp mq
    intro a b ma mb ea eb
    rw [profile] at ma mb ea eb
    obtain ⟨u,v,lu,rv,hp⟩ := (advance ma (tail_ok (profile_padded _ _ _))).resolve_left ea
    obtain ⟨i,j,li,rj,hq⟩ := (advance mb (tail_ok (profile_padded _ _ _))).resolve_left eb
    obtain ⟨x,lx⟩ := branch first second out al rl lu li
    obtain ⟨y,ry⟩ := branch first second out ar rr rv rj
    refine join_twigs top inter_subset_right ?_ ?_ ?_ ?_ lx ry hp hq w.ok ?_
    · rw [GuideTree.bag,GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
    · intro v hv
      obtain ⟨m,d⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨both (mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_inter.mp d).1⟩),
        (mem_inter.mp m).2⟩
    · rw [restrict_mask _ first]
      exact fits_slot ma
    · rw [restrict_mask _ second]
      exact fits_slot mb
    rw [restrict_mask _ out]
    exact .refl _

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
