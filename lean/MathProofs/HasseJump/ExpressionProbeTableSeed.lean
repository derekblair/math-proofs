import MathProofs.HasseJump.ExpressionProbeNames

/-! # The required tags and the first layer of vacant owners -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)
open Cuts.Numeric (code)

variable {p : Poset} {f : Check} {T W : Finset (Fin p.code.N)}
  {b : Bank} {B : Finset (Fin p.code.N × Bool)} {s : Tickets}

private theorem greedy_list (ok : Checks f) (xs : List (Fin p.code.N × Bool)) :
    Lists ((xs.map name).reverse.foldl (add f p) []) (greedy (target false p) xs) := by
  classical
  induction xs with
  | nil => exact ⟨by simp,by simp [greedy],by simp⟩
  | cons t xs ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,add,greedy]
    by_cases h : Spanned (target false p) (greedy (target false p) xs) t
    · rw [(ok p ih t).mpr h,Bool.cond_true,if_pos h]
      exact ih
    · have no := Bool.eq_false_iff.mpr (mt (ok p ih t).mp h)
      rw [no,Bool.cond_false,if_neg h]
      exact ih.push (fun m => h (spanned_mem m))

theorem seed_spec (ok : Checks f) (p : Poset) (T W : Finset (Fin p.code.N)) :
    ∃ B, Lists (seed f (input p T W)) B ∧ Matching (target false p) W (allowed T W) B := by
  let xs := Frontier.Exact.row W ×ˢ [false,true]
  have raw : tags (code W) = xs.map name :=
    HasseTreedepth.List.map_product (Frontier.Exact.row W) [false,true] Fin.val id
  have all : xs.toFinset = owners W := by
    ext t
    rcases t with ⟨x,d⟩
    have both : d ∈ [false,true] := by cases d <;> simp
    rw [List.mem_toFinset,List.mem_product,and_iff_left both,← List.mem_toFinset,
      Frontier.Exact.row_set,owners,mem_product,and_iff_left (mem_univ d)]
  obtain ⟨ind,small,span⟩ := greedy_spec (target false p) xs
  rw [all] at small
  refine ⟨greedy (target false p) xs,?_,?_,?_,ind,?_⟩
  · change Lists ((tags (code W)).reverse.foldl (add f p) []) _
    rw [raw]
    exact greedy_list ok xs
  · exact fun _ m => mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp h).2 (mem_product.mp (small m)).1⟩
  · exact fun _ m _ _ miss _ => (miss (mem_product.mp (small m)).1).elim
  · rw [inter_eq_left.mpr small]
    exact fun t ht => span t (List.mem_toFinset.mp (all.symm ▸ ht))

/-- Every tag in the layer has a ticket. All tickets carry a valid
shortest exchange, allowing arbitrary preferences between tied paths. -/
structure LayerTable (p : Poset) (W U : Finset (Fin p.code.N))
    (B : Finset (Fin p.code.N × Bool)) (j : ℕ) (s : Tickets) : Prop where
  has : ∀ t ∈ owners (layer (target false p) W U B j), ∃ c, (name t,c) ∈ s
  origin : ∀ a ∈ s, ∃ t ∈ owners (layer (target false p) W U B j), name t = a.1 ∧
    ∃ C, Lists a.2 C ∧ Moved (target false p) W U B (layer (target false p) W U B j) t.1 C

private theorem missing_iff (h : Lists b B) (x : Fin p.code.N) :
    (!(b.any fun u => decide (u.1 = x.val))) = true ↔ Missing B x := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  constructor
  · exact fun no t m e => no ⟨_,h.has t m,decide_eq_true (congrArg Fin.val e)⟩
  · rintro miss ⟨u,m,e⟩
    obtain ⟨t,ht,rfl⟩ := h.origin u m
    exact miss _ ht (Fin.ext (of_decide_eq_true e))

theorem start_spec (sub : W ⊆ T) (h : Lists b B) (valid : Matching (target false p) W (allowed T W) B) :
    LayerTable p W (allowed T W) B 0 (start (input p T W) b) := by
  have avail := free_list p T W sub
  constructor
  · intro t ht
    obtain ⟨freeOwner,miss⟩ := source_iff.mp (mem_product.mp ht).1
    exact ⟨b,List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨avail.has t (mem_product.mpr ⟨freeOwner,mem_univ _⟩),(missing_iff h _).mpr miss⟩,rfl⟩⟩
  · intro a m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    obtain ⟨old,test⟩ := List.mem_filter.mp hu
    obtain ⟨t,ht,rfl⟩ := avail.origin _ old
    have miss := (missing_iff h t.1).mp test
    refine ⟨t,mem_product.mpr ⟨source_iff.mpr ⟨(mem_product.mp ht).1,miss⟩,mem_univ _⟩,
      rfl,B,h,valid,rfl,miss,fun _ e => spanned_mem e,fun _ e _ => e,?_⟩
    exact fun _ _ _ _ _ e => spanned_mem e

end HasseJump.Clique.Search.Probe.Table
