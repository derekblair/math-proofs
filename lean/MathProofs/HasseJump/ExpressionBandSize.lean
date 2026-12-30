import MathProofs.HasseJump.ExpressionBandTape

/-! # Linear tape length at fixed spread

Only earlier neighbours cost links. Their offsets from the current
vertex are distinct and at most the spread, whichever way the arcs run.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param Finset
open Slots.Syntax (named encode_length)

variable (q : Poset)

private theorem links_le (v : Fin (graph q).N) (xs : List (Fin (graph q).N))
    (nd : xs.Nodup) (fresh : v ∉ xs) (order : ∀ x ∈ xs, x.val ≤ v.val) :
    (Sweep.contacts (V := Fin (graph q).N) (windows q) (graph q).rel v xs).length ≤ spread q := by
  have : IsStrictOrder _ q.code.rel := q.isPoset
  let out := xs.filter fun x => decide ((graph q).rel v x)
  let inc := xs.filter fun x => decide ((graph q).rel x v)
  let s := out.toFinset ∪ inc.toFinset
  have left (x) : x ∈ out.toFinset ↔ x ∈ xs ∧ Covers q.code.rel v x := by
    simp only [out,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_congr_right fun _ => graph_iff q v x
  have right (x) : x ∈ inc.toFinset ↔ x ∈ xs ∧ Covers q.code.rel x v := by
    simp only [inc,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_congr_right fun _ => graph_iff q x v
  have dis : Disjoint out.toFinset inc.toFinset := by
    refine disjoint_left.mpr fun x hx hy => irrefl_of q.code.rel v ?_
    exact trans_of q.code.rel ((left x).mp hx).2.1 ((right x).mp hy).2.1
  have size : (Sweep.contacts (V := Fin (graph q).N) (windows q) (graph q).rel v xs).length = s.card := by
    simp only [Sweep.contacts,List.length_append,List.length_map]
    rw [show s = out.toFinset ∪ inc.toFinset from rfl,card_union_of_disjoint dis,
      List.toFinset_card_of_nodup (show out.Nodup from nd.filter _),
      List.toFinset_card_of_nodup (show inc.Nodup from nd.filter _)] <;> rfl
  have span (x) (hx : x ∈ s) : x.val < v.val ∧ v.val ≤ x.val + spread q := by
    have m : x ∈ xs ∧ v.val ≤ x.val + spread q := by
      rcases mem_union.mp hx with a | a
      · obtain ⟨u,e⟩ := (left x).mp a
        exact ⟨u,((spread_le_iff q _).mp le_rfl v x e).1⟩
      · obtain ⟨u,e⟩ := (right x).mp a
        exact ⟨u,((spread_le_iff q _).mp le_rfl x v e).2⟩
    have ne : x ≠ v := fun eq => fresh (eq ▸ m.1)
    exact ⟨lt_of_le_of_ne (order x m.1) (fun e => ne (Fin.ext e)),m.2⟩
  let offset := fun x : Fin (graph q).N => v.val - x.val - 1
  have inj : Set.InjOn offset (↑s : Set (Fin (graph q).N)) := by
    intro x hx y hy eq
    have a := span x hx
    have b := span y hy
    unfold offset at eq
    exact Fin.ext (by omega)
  have sub : s.image offset ⊆ range (spread q) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := span x hx
    rw [mem_range]
    unfold offset
    omega
  rw [size,← card_image_of_injOn inj]
  exact (card_le_card sub).trans_eq (card_range _)

private theorem compile_length (xs : List (Fin (graph q).N)) (nd : xs.Nodup)
    (order : xs.Pairwise fun x y => y.val ≤ x.val) :
    (Sweep.compile (V := Fin (graph q).N) (windows q) (graph q).rel xs).nodes ≤ (spread q+3)*xs.length + 1 := by
  induction xs with
  | nil => simp [Sweep.compile,Term.nodes]
  | cons v xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp order
    have a := ih nd sorted
    have b := links_le q v xs nd fresh first
    have step (V K : Type) (A : Intervals V K) (G : V → V → Prop)
        [DecidableRel G] (x : V) (l : List V) :
        (Sweep.compile A G (x :: l)).nodes =
          (Sweep.compile A G l).nodes + 1 + 1 + 1 + (Sweep.contacts A G x l).length := by
      rw [Sweep.compile,Term.nodes_links,Sweep.introduce,Term.nodes,Term.nodes,Term.nodes]
    have eq := step (Fin (graph q).N) _ (windows q) (graph q).rel v xs
    rw [eq,List.length_cons,Nat.mul_succ]
    omega

theorem program_linear : (program q).length ≤ (spread q+3)*q.code.N + 1 := by
  let cmp := fun x y : Fin q.code.N => decide (y.val ≤ x.val)
  let xs := (List.finRange q.code.N).mergeSort cmp
  have sorted : xs.Pairwise (fun x y => cmp x y = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ a b => b.trans a
    · simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  simp only [cmp,decide_eq_true_eq] at sorted
  have perm : xs.Perm (List.finRange q.code.N) := List.mergeSort_perm _ _
  have h := compile_length q xs (perm.nodup_iff.mpr (List.nodup_finRange _)) sorted
  erw [perm.length_eq,List.length_finRange] at h
  erw [program_eq,named,Slots.Syntax.Compiler.encode_number,encode_length]
  exact h

theorem discover_linear :
    (discover q).2.2.length ≤ 2*q.code.N + (band q+1)*(Profiles.quotient q).code.N + 1 := by
  obtain ⟨t,_,_,e,len⟩ := discover_spec q
  have h := program_linear (Profiles.quotient q)
  rw [e]
  change (named t).length ≤ _
  unfold band
  rw [Nat.add_mul] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

end HasseJump.Clique.Search.Band
