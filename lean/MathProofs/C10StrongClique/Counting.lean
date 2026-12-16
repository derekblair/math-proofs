import MathProofs.C10StrongClique.Fan

/-! Charge every edge inside the clique once. The only other degree
slots counted are those leading out of the clique. -/

namespace C10Profile.Fan

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {k d : ℕ} (F : Fan G H k)

noncomputable def outside (v : V) : Finset V := (G.neighborFinset v).filter F.Out

theorem slots (cap : ∀ v, G.degree v ≤ d)
    (z : V) (s : Finset (Fin k)) (h : ∀ i ∈ s, G.Adj z (F.c i)) :
    (F.outside z).card + s.card ≤ d := by
  let N := G.neighborFinset z
  have hs : s.map F.c ⊆ N.filter (fun x => ¬ F.Out x) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h _ hi),fun q => q i rfl⟩
  have b := card_le_card hs
  rw [card_map] at b
  apply (Nat.add_le_add_left b _).trans
  rw [outside, show N = G.neighborFinset z from rfl, card_filter_add_card_filter_not,
    card_neighborFinset_eq_degree]
  exact cap z

theorem core_slots (cap : ∀ v, G.degree v ≤ d) (i : Fin k) :
    (F.outside (F.c i)).card + (k-1) ≤ d := by
  have b := F.slots cap (F.c i) (univ.erase i) (fun j hj => F.clique i j (ne_of_mem_erase hj).symm)
  simpa using b

theorem core_cap (sub : H ≤ G) (cap : ∀ v, G.degree v ≤ d) (i : Fin k)
    {x : V} (ox : F.Out x) (nx : x ≠ F.l i) (adj : G.Adj x (F.c i)) :
    k+1 ≤ d := by
  have a : x ∈ F.outside (F.c i) := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,ox⟩
  have b : F.l i ∈ F.outside (F.c i) :=
    mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub (F.spoke i)),F.leaf_out i⟩
  have h := F.core_slots cap i
  have n : ¬ (F.outside (F.c i)).card ≤ 1 := fun sm => nx (card_le_one.mp sm _ a _ b)
  omega

variable [DecidableRel H.Adj]

theorem count (sub : H ≤ G) (cap : ∀ v, G.degree v ≤ d) (B : Finset (Sym2 V))
    (cover : ∀ ⦃x y⦄, F.Out x → F.Out y → H.Adj x y → s(x,y) ∈ B) :
    H.edgeFinset.card ≤ k.choose 2 + k*(d-(k-1)) + B.card := by
  let I := (⊤ : SimpleGraph (Fin k)).edgeFinset.image (Sym2.map F.c)
  let Q := (univ : Finset (Fin k)).sigma fun i => F.outside (F.c i)
  let O : Finset (Sym2 V) := Q.image fun t => s(F.c t.1, t.2)
  have ic : I.card ≤ k.choose 2 := by
    apply card_image_le.trans
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have oc : O.card ≤ k*(d-(k-1)) := by
    apply card_image_le.trans
    dsimp only [Q]
    rw [card_sigma]
    calc
      _ ≤ ∑ _i : Fin k, (d-(k-1)) :=
        sum_le_sum (fun i _ => by have := F.core_slots cap i; omega)
      _ = _ := by simp
  have hit (i : Fin k) (y : V) (h : H.Adj (F.c i) y) : s(F.c i,y) ∈ I ∪ O := by
    by_cases out : F.Out y
    · exact mem_union_right _ (mem_image.mpr ⟨⟨i,y⟩,mem_sigma.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub h),out⟩⟩,rfl⟩)
    unfold Out at out
    push Not at out
    obtain ⟨j,rfl⟩ := out
    exact mem_union_left _ (mem_image.mpr ⟨s(i,j),mem_edgeFinset.mpr
      ((⊤ : SimpleGraph (Fin k)).mem_edgeSet.mpr (fun e => h.ne (congrArg F.c e))),rfl⟩)
  have incl : H.edgeFinset ⊆ (I ∪ O) ∪ B := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases ox : F.Out x
      · by_cases oy : F.Out y
        · exact mem_union_right _ (cover ox oy h)
        unfold Out at oy
        push Not at oy
        obtain ⟨i,rfl⟩ := oy
        rw [Sym2.eq_swap]
        exact mem_union_left _ (hit i _ h.symm)
      unfold Out at ox
      push Not at ox
      obtain ⟨i,rfl⟩ := ox
      exact mem_union_left _ (hit i _ h)
  have a := card_le_card incl
  have b := card_union_le (I ∪ O) B
  have c := card_union_le I O
  omega

theorem star_count (sub : H ≤ G) (cap : ∀ v, G.degree v ≤ d) (z : V)
    (s : Finset (Fin k)) (h : ∀ i ∈ s, G.Adj z (F.c i))
    (cover : ∀ ⦃x y⦄, F.Out x → F.Out y → H.Adj x y → x = z ∨ y = z) :
    H.edgeFinset.card ≤ k.choose 2 + k*(d-(k-1)) + (d-s.card) := by
  let B := (F.outside z).image fun t => s(z,t)
  have b : B.card ≤ d-s.card := card_image_le.trans (by have := F.slots cap z s h; omega)
  apply (F.count sub cap B _).trans (Nat.add_le_add_left b _)
  intro x y ox oy xy
  rcases cover ox oy xy with rfl | rfl
  · exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub xy),oy⟩,rfl⟩
  · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub xy.symm),ox⟩,
      Sym2.eq_swap⟩

end C10Profile.Fan
