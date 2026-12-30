import MathProofs.HasseJump.ExpressionProbeTable

/-! # Relating tag directories to finite sets -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Cuts.Numeric (code inside full takeOut)
open Profiles (target)

variable {n : ℕ}

def name (t : Fin n × Bool) : Tag := (t.1.val,t.2)

theorem name_injective : Function.Injective (@name n) :=
  fun _ _ e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd ℕ Bool) e)

structure Lists (b : Bank) (B : Finset (Fin n × Bool)) : Prop where
  clean : b.Nodup
  has : ∀ t ∈ B, name t ∈ b
  origin : ∀ u ∈ b, ∃ t ∈ B, name t = u

def Checks (f : Check) :=
  ∀ (p : Poset) {b : Bank} {B : Finset (Fin p.code.N × Bool)}, Lists b B →
    ∀ t, f (p,b,name t) = true ↔ Spanned (target false p) B t

theorem same_iff (a b : Tag) : same a b = true ↔ a = b := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff]

theorem tag_mem (xs : List ℕ) (t : Tag) : t ∈ tags xs ↔ t.1 ∈ xs := by
  rcases t with ⟨i,d⟩
  have both : d ∈ [false,true] := by cases d <;> simp
  rw [tags,List.mem_product,and_iff_left both]

variable {b : Bank} {B : Finset (Fin n × Bool)}

theorem Lists.mem (h : Lists b B) (t : Fin n × Bool) : name t ∈ b ↔ t ∈ B := by
  refine ⟨fun m => ?_,h.has t⟩
  obtain ⟨u,hu,e⟩ := h.origin _ m
  exact name_injective e ▸ hu

theorem Lists.length (h : Lists b B) : b.length = B.card := by
  rw [← List.toFinset_card_of_nodup h.clean]
  symm
  refine card_nbij (@name n) ?_ name_injective.injOn ?_
  · intro t m
    exact List.mem_toFinset.mpr (h.has t m)
  · intro u m
    exact h.origin u (List.mem_toFinset.mp m)

theorem Lists.push (h : Lists b B) {t : Fin n × Bool} (fresh : t ∉ B) :
    Lists (name t :: b) (insert t B) := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => fresh ((h.mem t).mp m),h.clean⟩,?_,?_⟩
  · intro u m
    rcases mem_insert.mp m with rfl | old
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.has _ old)
  · intro u m
    rcases List.mem_cons.mp m with rfl | old
    · exact ⟨t,mem_insert_self ..,rfl⟩
    obtain ⟨v,hv,e⟩ := h.origin _ old
    exact ⟨v,mem_insert_of_mem hv,e⟩

theorem Lists.remove (h : Lists b B) (t : Fin n × Bool) :
    Lists (drop b (name t)) (B.erase t) := by
  refine ⟨h.clean.filter _,?_,?_⟩
  · intro u m
    obtain ⟨ne,old⟩ := mem_erase.mp m
    refine List.mem_filter.mpr ⟨h.has u old,?_⟩
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,same_iff]
    exact fun e => ne (name_injective e)
  · intro u m
    obtain ⟨old,test⟩ := List.mem_filter.mp m
    obtain ⟨v,hv,rfl⟩ := h.origin _ old
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,same_iff] at test
    exact ⟨v,mem_erase.mpr ⟨fun e => test (congrArg name e),hv⟩,rfl⟩

theorem Lists.trim (h : Lists b B) : Lists (clip n b) B := by
  have clean : (tags (List.range n)).Nodup :=
    List.nodup_range.product (by decide : [false,true].Nodup)
  refine ⟨clean.filter _,?_,?_⟩
  · intro t ht
    exact List.mem_filter.mpr ⟨(tag_mem _ _).mpr (List.mem_range.mpr t.1.isLt),
      List.any_eq_true.mpr ⟨_,h.has t ht,(same_iff _ _).mpr rfl⟩⟩
  · intro u hu
    obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (List.mem_filter.mp hu).2
    rw [(same_iff _ _).mp e]
    exact h.origin v hv

theorem tags_code (S : Finset (Fin n)) : Lists (tags (code S)) (owners S) := by
  have nd : (code S).Nodup := (Frontier.Exact.row_nd S).map Fin.val_injective
  refine ⟨nd.product (by decide : [false,true].Nodup),?_,?_⟩
  · exact fun t ht => (tag_mem _ _).mpr ((inside S t.1).mpr (mem_product.mp ht).1)
  · rintro ⟨i,d⟩ h
    have m : i ∈ code S := (tag_mem _ _).mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨(x,d),mem_product.mpr ⟨(inside S x).mp (List.mem_map_of_mem hx),mem_univ _⟩,rfl⟩

def input (p : Poset) (T W : Finset (Fin p.code.N)) : Input := (p,code T,code W)

def allowed (T W : Finset (Fin n)) := univ \ (T \ W)

theorem free_list (p : Poset) (T W : Finset (Fin p.code.N)) (sub : W ⊆ T) :
    Lists (free (input p T W)) (owners (allowed T W \ W)) := by
  have eq : allowed T W \ W = univ \ T := by
    ext x
    simp only [allowed,mem_sdiff,mem_univ,true_and]
    exact ⟨fun h t => h.1 ⟨t,h.2⟩,fun h => ⟨fun m => h m.1,fun m => h (sub m)⟩⟩
  have e := (Cuts.Numeric.select univ (subset_univ T)).2
  rw [full] at e
  change Lists (tags (takeOut (List.range p.code.N) (code T))) _
  rw [eq,e]
  exact tags_code _

end HasseJump.Clique.Search.Probe.Table
