import MathProofs.HasseJump.RealizationCost
import MathProofs.HasseJump.Certificate

/-! # Construct a schedule and parent table from a forest order -/
namespace HasseJump.ForestSchedule
open HasseTreedepth Param Refinement

variable {V : Type} [DecidableEq V]

def order (l : List V) (r : V → V → Bool) :=
  l.foldl (splitAtTest fun a x => r x a) l

def path (l : List V) (r : V → V → Bool) (x : V) :=
  (order l (flip r)).filter fun y => r x y && !decide (x = y)

def layout (l : List V) (r : V → V → Bool) :=
  (order l r).map fun x => (x, path l r x)

omit [DecidableEq V] in
theorem sorted_order (l : List V) (total : ∀ x, x ∈ l) (r : V → V → Bool)
    (re : ∀ x, r x x = true) (tr : ∀ x y z, r x y = true → r y z = true → r x z = true) :
    (order l r).Pairwise (fun x y => r y x = true → r x y = true) := by
  apply (sorted (fun a x => r x a) l l (R := fun _ _ => True)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)).imp
  intro x y h e
  exact ((monotone h (fun a => tr y x a e)).2 y (List.mem_reverse.mpr (total y))).trans (re y)

variable {G : V → V → Prop} {d : ℕ}

omit [DecidableEq V] in
private theorem chain_info (F : ElimForest V G d) {x : V} {a : List V}
    (h : Chain F.parent x a) :
    a.Pairwise (fun u v => Anc F.parent v u ∧ F.depth u < F.depth v) ∧
      ∀ u ∈ a, Anc F.parent x u ∧ F.depth u < F.depth x := by
  induction h with
  | root => simp
  | cons y x a hy _ ih =>
    have de := F.depth_parent x y hy
    refine ⟨List.pairwise_append.mpr ⟨ih.1,by simp,?_⟩,?_⟩
    · simpa using ih.2
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨e,lt⟩ := ih.2 u h
      exact ⟨.head hy e,by omega⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨.single hy,by omega⟩

theorem correct (F : ElimForest V G d) (l : List V) (nd : l.Nodup) (tot : ∀ x, x ∈ l)
    (r : V → V → Bool) (eq : ∀ x y, r x y = true ↔ Anc F.parent x y) :
    IsSched F.parent (layout l r) := by
  have re x := (eq x x).mpr .refl
  have tr x y z (h : r x y = true) (g : r y z = true) :=
    (eq x z).mpr (((eq _ _).mp h).trans ((eq _ _).mp g))
  have down := sorted_order l tot r re tr
  have up := sorted_order l tot (flip r) re (fun x y z a b => tr z y x b a)
  have pm (s : V → V → Bool) : (order l s).Perm l := perm _ _ _
  have he : (layout l r).map Prod.fst = order l r := by simp [layout,Function.comp_def]
  have mem (x) := (pm r).mem_iff.mpr (tot x)
  have below (x y) : y ∈ path l r x ↔ Anc F.parent x y ∧ x ≠ y := by
    simp [path,(pm (flip r)).mem_iff,tot,eq]
  refine ⟨he.symm ▸ (pm r).nodup_iff.mpr nd, ?_, fun x => he.symm ▸ mem x, ?_⟩
  · intro q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,ha,_⟩ := forest_chain F x
    have info := chain_info F ha
    have hp : (path l r x).Perm a := by
      apply (List.perm_ext_iff_of_nodup (((pm (flip r)).nodup_iff.mpr nd).filter _)
        (info.1.imp (fun h e => h.2.ne (congrArg F.depth e)))).mpr
      intro y
      change y ∈ path l r x ↔ y ∈ a
      rw [below]
      exact ⟨fun h => (chain_of_anc ha h.1).resolve_left (Ne.symm h.2),
        fun h => ⟨(info.2 y h).1, fun e => (info.2 y h).2.ne (congrArg F.depth e.symm)⟩⟩
    have same : path l r x = a := by
      apply List.Perm.eq_of_pairwise (le := fun u v => Anc F.parent v u) _ _
        (info.1.imp fun h => h.1) hp
      · intro u v _ _ h g
        rcases ancestor_depth F h with e | e
        · exact e.symm
        rcases ancestor_depth F g with e | e <;> first | assumption | omega
      · apply (up.filter _).imp_of_mem
        intro u v hu hv h
        rcases common_path ((below _ _).mp hu).1 ((below _ _).mp hv).1 with e | e
        · exact (eq _ _).mp (h ((eq _ _).mpr e))
        · exact e
    exact same.symm ▸ ha
  · intro q hq y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    rw [he]
    change (order l r).idxOf x < (order l r).idxOf y
    have hx := idxOf_lt_length (mem x)
    have hz := idxOf_lt_length (mem y)
    obtain ⟨a,b⟩ := (below x y).mp hy
    have lt := (ancestor_depth F a).resolve_left b
    rcases lt_trichotomy ((order l r).idxOf x) ((order l r).idxOf y) with h | h | h
    · exact h
    · exact False.elim (b (posUnder_injective_of_mem mem h))
    · have g := List.pairwise_iff_getElem.mp down _ _ hz hx h
      rw [List.getElem_idxOf,List.getElem_idxOf] at g
      have := (ancestor_depth F ((eq y x).mp (g ((eq x y).mpr a)))).resolve_left (Ne.symm b)
      omega
end HasseJump.ForestSchedule
