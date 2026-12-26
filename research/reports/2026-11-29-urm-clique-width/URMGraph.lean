import URMEvaluator
import URMBipartite

namespace URMPortEncoding.Machine
open URMCliquePorts
variable {V L : Type*} [DecidableEq V] [DecidableEq L]
  {G : V → V → Prop} {p : V → V}

omit [DecidableEq V] [DecidableEq L] in
theorem safe_of_ports (p : V → V) (t : Term V L) (ok : t.Valid)
    (up : ∀ S a, Context S a t.support t.label t.edge →
      Set.InjOn a {x | OpenAt p S x}) :
    Safe p t := by
  classical
  have track (u : Term V L) (valid : u.Valid) (inj : Set.InjOn u.label {x | OpenAt p u.support x}) :
      Trackable p u := by
    have fin : u.support.Finite := by
      apply ((table u).toFinset.finite_toSet.image Prod.fst).subset
      intro x hx
      exact ⟨(x,u.label x), List.mem_toFinset.mpr
        ((table_spec u valid _ _).mpr ⟨hx,rfl⟩), rfl⟩
    have sub : {x | OpenAt p u.support x} ⊆ u.support := fun _ hx => hx.1
    refine ⟨((fin.subset sub).image u.label).toFinset, inj, ?_⟩
    intro i
    rw [Set.Finite.mem_toFinset]
    rfl
  induction t with
  | vertex => trivial
  | join t R ih => exact ih ok fun S a c => up S a (c.join R)
  | rename t f ih =>
    exact ⟨ih ok fun S a c => up S a (c.rename f),
      track _ ok (up _ _ (.start _))⟩
  | union l r il ir =>
    have root := track _ ok (up _ _ (.start _))
    rw [Term.Valid] at ok
    refine ⟨il ok.2.1 ?_,ir ok.2.2 ?_,root⟩
    · intro S a c
      exact up S a (c.union _ ok.1 (l.union r).label
        (fun x hx => by simp [Term.label,hx]) r.edge)
    · intro S a c
      apply up
      have k := c.union _ ok.1.symm (l.union r).label
        (fun x hx => by simp [Term.label,Set.disjoint_right.mp ok.1 hx]) l.edge
      simpa only [Term.support, Term.edge, Set.union_comm, or_comm] using k

omit [DecidableEq L] in
theorem safe_of_unique (sym : ∀ ⦃x y⦄, G x y → G y x) (h : UniqueMate G p)
    (t : Term V L) (ok : t.Valid)
    (up : ∀ S a, Context S a t.support t.label t.edge → Cut G S a) :
    Safe p t :=
  safe_of_ports p t ok fun _ _ c => port sym h.1 h.2 (up _ _ c)

theorem evaluate_closed (t : Term V L) (ok : t.Valid) (all : t.support = Set.univ)
    (sym : ∀ ⦃x y⦄, t.edge x y → t.edge y x) (h : UniqueMate t.edge p) :
    evaluate p t = some ∅ := by
  have safe := safe_of_unique sym h t ok fun _ _ c => ⟨_, all ▸ c⟩
  obtain ⟨w,out⟩ := evaluate_complete p h.1.inv t ok safe
  have state := evaluate_sound p h.1.inv t ok w out
  have empty : w = ∅ := by
    ext i
    simp [state.2, OpenAt, all]
  rwa [empty] at out

theorem bipartite_acceptance [Fintype V] (t : Term V L) (ok : t.Valid)
    (all : t.support = Set.univ) (sym : ∀ ⦃x y⦄, t.edge x y → t.edge y x)
    (side : V → Prop) (cross : ∀ ⦃x y⦄, t.edge x y → (side x ↔ ¬ side y)) :
    (IsMatching t.edge p ∧ evaluate p t = some ∅ ∧ Bridges t.edge p) ↔
      UniqueMate t.edge p :=
  ⟨fun h => unique_of_bridges h.1 h.2.2,
   fun h => ⟨h.1,evaluate_closed t ok all sym h,bridges_of_bipartite h sym side cross⟩⟩

end URMPortEncoding.Machine
