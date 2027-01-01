import MathProofs.HasseJump.ExpressionCorePruneRows

/-! # Completeness of greedy pruning and the final obstruction

A removed vertex can have its only twin outside a given subset. In
that case move the subset across the twin and continue on the tail.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Finset
open Profiles (target)

variable (d : Bool) (p : Poset)

theorem suffix (t : ℕ) (gone : List ℕ) :
    ∃ xs : List (Fin p.code.N), (advance d p)^[t] gone = gone ++ xs.map Fin.val ∧
      xs.Nodup ∧ (∀ x ∈ xs, x.val ∉ gone) ∧
      ((∀ x : Fin p.code.N, x.val ∉ gone → x ∈ xs) → Thin d p xs) ∧
      (xs.length < t → choices d p (gone ++ xs.map Fin.val) = []) := by
  induction t generalizing gone with
  | zero =>
    exact ⟨[],(List.append_nil gone).symm,by simp,by simp,fun _ => True.intro,
      fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases e : choices d p gone with
    | nil =>
      have step : advance d p gone = gone := by simp [advance,e]
      rw [step,Function.iterate_fixed step]
      exact ⟨[],(List.append_nil gone).symm,by simp,by simp,fun _ => True.intro,
        fun _ => by simpa using e⟩
    | cons i rest =>
      have step : advance d p gone = gone ++ [i] := by simp [advance,e]
      have hit : i ∈ choices d p gone := by rw [e]; exact List.mem_cons_self
      have m := (Woods.mem_live p gone i).mp (List.mem_filter.mp hit).1
      let x : Fin p.code.N := ⟨i,m.1⟩
      obtain ⟨xs,eq,nd,fresh,thin,halt⟩ := ih (gone ++ [i])
      have old (y) (hy : y ∈ xs) : y.val ∉ gone :=
        fun a => fresh y hy (List.mem_append.mpr (.inl a))
      have absent : x ∉ xs := fun a => fresh x a (List.mem_append.mpr (.inr List.mem_cons_self))
      have before (y) (hy : y ∈ x :: xs) : y.val ∉ gone := by
        rcases List.mem_cons.mp hy with rfl | a
        · exact m.2
        · exact old y a
      refine ⟨x :: xs,?_,List.nodup_cons.mpr ⟨absent,nd⟩,before,?_,?_⟩
      · simp [step,eq,x]
      · intro all
        have full : (x :: xs).toFinset = remaining p gone := by
          ext y
          rw [List.mem_toFinset,mem_remaining]
          exact ⟨before y,all y⟩
        rw [Thin,full]
        refine ⟨((mem_choices d p gone x).mp hit).2,thin ?_⟩
        intro y hy
        have off : y.val ∉ gone := fun a => hy (List.mem_append.mpr (.inl a))
        have ne : y ≠ x := fun a => hy (List.mem_append.mpr (.inr
          (List.mem_singleton.mpr (congrArg Fin.val a))))
        exact (List.mem_cons.mp (all y off)).resolve_left ne
      · intro small
        rw [List.length_cons] at small
        simpa [x] using halt (Nat.lt_of_succ_lt_succ small)

theorem listed (h : passes d p = true) :
    ∃ xs : List (Fin p.code.N), xs.map Fin.val = order d p ∧ xs.Nodup ∧
      (∀ x, x ∈ xs) ∧ Thin d p xs := by
  obtain ⟨xs,eq,nd,_,thin,_⟩ := suffix d p p.code.N []
  rw [List.nil_append] at eq
  rw [passes,decide_eq_true_eq,order,eq,List.length_map] at h
  have full : xs.toFinset = univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by
      rw [card_univ,Fintype.card_fin,List.toFinset_card_of_nodup nd,h])
  have all (x) : x ∈ xs := List.mem_toFinset.mp (full.symm ▸ mem_univ x)
  exact ⟨xs,eq.symm,nd,all,thin fun x _ => all x⟩

theorem failure (miss : passes d p = false) :
    let s := remaining p (order d p)
    s.Nonempty ∧ ∀ x ∈ s, ¬ Removable d p s x := by
  obtain ⟨xs,eq,nd,_,_,halt⟩ := suffix d p p.code.N []
  have len : xs.length ≤ p.code.N := by
    simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_univ xs.toFinset
  rw [passes,decide_eq_false_iff_not,order,eq,List.nil_append,List.length_map] at miss
  have small := lt_of_le_of_ne len miss
  apply obstructed d p (order d p)
  · rwa [order,eq,List.nil_append,List.length_map]
  · rw [order,eq]
    exact halt small

def replace (u v x : Fin p.code.N) := if x = v then u else x

theorem replace_eq {s : Finset (Fin p.code.N)} {u v : Fin p.code.N}
    (hu : u ∈ s) (tw : Same d p s v u) (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
    target d p (replace p u v x) (replace p u v y) ↔ target d p x y := by
  have mem : replace p u v x ∈ s := by unfold replace; split <;> assumption
  calc
    _ ↔ target d p (replace p u v x) y := by
      by_cases e : y = v
      · subst y
        rw [show replace p u v v = u from ite_eq_left rfl]
        exact (tw _ mem).2.symm
      · rw [show replace p u v y = y from ite_eq_right e]
    _ ↔ target d p x y := by
      by_cases e : x = v
      · subst x
        rw [show replace p u v v = u from ite_eq_left rfl]
        exact (tw _ hy).1.symm
      · rw [show replace p u v x = x from ite_eq_right e]

private theorem transport (s : Finset (Fin p.code.N)) (f : Fin p.code.N → Fin p.code.N)
    (inj : Set.InjOn f ↑s) (eq : ∀ x ∈ s, ∀ y ∈ s, target d p (f x) (f y) ↔ target d p x y)
    (hit : ∃ x ∈ s.image f, Removable d p (s.image f) x) :
    ∃ x ∈ s, Removable d p s x := by
  obtain ⟨a,ha,h⟩ := hit
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  refine ⟨x,hx,?_⟩
  rcases h with leaf | ⟨b,hb,ne,tw⟩
  · have lift (y) (hy : y ∈ s) (a : HasseAdj p.code.rel x y) :
        HasseAdj p.code.rel (f x) (f y) := by
      cases d
      · exact (eq x hx y hy).mpr a
      · exact a.imp (eq x hx y hy).mpr (eq y hy x hx).mpr
    exact .inl fun y hy z hz a b =>
      inj hy hz (leaf _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hz) (lift y hy a) (lift z hz b))
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine .inr ⟨y,hy,fun e => ne (congrArg f e),fun z hz => ?_⟩
    obtain ⟨l,r⟩ := tw _ (mem_image_of_mem f hz)
    exact ⟨(eq x hx z hz).symm.trans (l.trans (eq y hy z hz)),
      (eq z hz x hx).symm.trans (r.trans (eq z hz y hy))⟩

private theorem inside (xs : List (Fin p.code.N)) (thin : Thin d p xs)
    (s : Finset (Fin p.code.N)) (hs : s.Nonempty) (sub : ∀ y ∈ s, y ∈ xs) :
    ∃ x ∈ s, Removable d p s x := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨a,ha⟩ := hs
    exact absurd (sub a ha) (by simp)
  | cons v xs ih =>
    rw [Thin] at thin
    have all (x) (hx : x ∈ s) := List.mem_toFinset.mpr (sub x hx)
    have tail (x) (hx : x ∈ s) (ne : x ≠ v) := (List.mem_cons.mp (sub x hx)).resolve_left ne
    by_cases hv : v ∈ s
    · rcases thin.1 with leaf | ⟨u,hu,ne,tw⟩
      · exact ⟨v,hv,.inl fun y hy z hz => leaf y (all y hy) z (all z hz)⟩
      by_cases present : u ∈ s
      · exact ⟨v,hv,.inr ⟨u,present,ne,fun z hz => tw z (all z hz)⟩⟩
      have inj : Set.InjOn (replace p u v) ↑s := by
        intro x hx y hy e
        unfold replace at e
        split at e <;> split at e
        · exact Eq.trans (by assumption : x = v) (Eq.symm (by assumption : y = v))
        · exact (present (e.symm ▸ hy : u ∈ s)).elim
        · exact (present (e ▸ hx : u ∈ s)).elim
        · exact e
      refine transport d p s _ inj (fun x hx y hy =>
        replace_eq d p hu tw x (all x hx) y (all y hy)) (ih thin.2 _ (hs.image _) ?_)
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      unfold replace
      split
      · exact (List.mem_cons.mp (List.mem_toFinset.mp hu)).resolve_left (Ne.symm ne)
      · exact tail x hx (by assumption)
    · exact ih thin.2 s hs fun x hx => tail x hx (fun e => hv (e ▸ hx))

theorem passes_iff : passes d p = true ↔ Hereditary d p := by
  constructor
  · intro h s hs
    obtain ⟨xs,_,_,all,thin⟩ := listed d p h
    exact inside d p xs thin s hs (fun x _ => all x)
  · intro h
    cases e : passes d p
    · obtain ⟨nonempty,stuck⟩ := failure d p e
      obtain ⟨x,hx,m⟩ := h _ nonempty
      exact (stuck x hx m).elim
    · rfl

end HasseJump.Clique.Search.Cores.Prune
