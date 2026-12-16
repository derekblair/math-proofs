import MathProofs.C10StrongClique.Contacts.Forced

/-! A selected exterior neighbor z at x forces a support neighbor of x
in each matched pair that z cannot reach. Count these neighbors before
allocating any degree slots to exterior edges. -/

namespace C10Profile.Contacts
open Ports Finset

variable {n d : ℕ} {l : Rel n} {s : Data n} {x : P n}

def Reaches (l : Rel n) (x : P n) (p : List (ℕ × ℕ)) :=
  ∀ i : Fin (n+5), l x (side i false) = true ∨ l x (side i true) = true ∨
    (Path l p[i.val]!.1 8 x (side i false) ∧ Path l p[i.val]!.2 8 x (side i true))

instance (p) : Decidable (Reaches l x p) := by unfold Reaches; infer_instance

private theorem sides {i j : Fin (n+5)} {a b : Bool} (e : side i a = side j b) :
    i = j ∧ a = b := by
  have h := congrArg Fin.val e
  change 2*i.val + a.toNat = 2*j.val + b.toNat at h
  cases a <;> cases b <;> simp at h ⊢ <;> omega

open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {c : P n ↪ V}

theorem reach_bound (ctx : Context G H c d l s) {p} (h : Reaches l x p) :
    (ext H c x).card ≤ d - (n+5) := by
  classical
  by_cases non : (ext H c x).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp non]
  obtain ⟨z,hz⟩ := non
  obtain ⟨e,oz⟩ := mem_filter.mp hz
  have edge := (H.mem_neighborFinset _ _).mp e
  have sees (i : Fin (n+5)) : ∃ b, G.Adj (c x) (c (side i b)) := by
    rcases h i with a|a|⟨u,v⟩
    · exact ⟨false,ctx.model.low _ _ a⟩
    · exact ⟨true,ctx.model.low _ _ a⟩
    have m := ctx.sub (ctx.model.pair i)
    rcases ctx.strong edge (ctx.model.pair i) with a|a|a|a|a|a|a|a
    · exact ⟨true,a.symm ▸ m⟩
    · exact ⟨false,a.symm ▸ m.symm⟩
    · exact (oz _ a).elim
    · exact (oz _ a).elim
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
    · exact (path8 ctx.model ctx.free u oz (ctx.sub edge).symm a).elim
    · exact (path8 ctx.model ctx.free v oz (ctx.sub edge).symm a).elim
  choose b hb using sees
  let j : Fin (n+5) ↪ V := ⟨fun i => c (side i (b i)),fun _ _ e => (sides (c.injective e)).1⟩
  have fit : univ.map j ⊆ G.neighborFinset (c x) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact (G.mem_neighborFinset _ _).mpr (hb i)
  have inc : ext H c x ⊆ G.neighborFinset (c x) \ univ.map j := by
    intro y hy
    obtain ⟨a,o⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (ctx.sub ((H.mem_neighborFinset _ _).mp a)),?_⟩
    intro hy
    obtain ⟨i,_,e⟩ := mem_map.mp hy
    exact o _ e.symm
  have r := card_le_card inc
  rw [card_sdiff_of_subset fit,card_map,card_univ,Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree] at r
  exact r.trans (Nat.sub_le_sub_right (ctx.cap _) _)

theorem opposite (ctx : Context G H c d l s) {i : Fin (n+5)} {z w : V}
    (hz : z ∈ ext H c (side i false)) (hw : w ∈ ext H c (side i true)) : z = w := by
  let f : Exchange.I (n+5) ↪ V := ⟨fun t => c (side t.1 t.2),by
    rintro ⟨j,a⟩ ⟨k,b⟩ h
    exact Prod.ext (sides (c.injective h)).1 (sides (c.injective h)).2⟩
  obtain ⟨a,o⟩ := mem_filter.mp hz
  obtain ⟨b,u⟩ := mem_filter.mp hw
  exact (Exchange.basic (H := H) (c := f) ⟨ctx.model.pair,ctx.small⟩).2 (i,false) z w
    (fun _ => o _) (fun _ => u _) ((H.mem_neighborFinset _ _).mp a)
    ((H.mem_neighborFinset _ _).mp b)

end C10Profile.Contacts
