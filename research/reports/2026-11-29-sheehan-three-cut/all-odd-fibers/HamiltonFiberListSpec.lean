import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Tactic

namespace HamiltonFiberListSpec
variable {α : Type*} [BEq α] [LawfulBEq α]
variable (Adj : α → α → Prop) [DecidableRel Adj]

/-- Returns the continuation, excluding the starting vertex. -/
def paths : Nat → α → List α → List (List α)
  | 0, _, U => if U.isEmpty then [[]] else []
  | n+1, u, U => U.flatMap fun v =>
      if Adj u v then (paths n v (U.erase v)).map (List.cons v) else []

theorem mem_paths (n : Nat) (u : α) (U P : List α) (h : U.length = n) :
    P ∈ paths Adj n u U ↔ P.Perm U ∧ List.IsChain Adj (u :: P) := by
  induction n generalizing u U P with
  | zero =>
    have hU : U = [] := List.length_eq_zero_iff.mp h
    subst U
    constructor
    · simp [paths]
      intro hP
      subst P
      exact ⟨rfl, List.isChain_singleton u⟩
    · intro hp
      have hP : P = [] := hp.1.eq_nil
      subst P
      simp [paths]
  | succ n ih =>
    constructor
    · intro hp
      rw [paths, List.mem_flatMap] at hp
      obtain ⟨v,hv,hp⟩ := hp
      split at hp
      next hadj =>
        rw [List.mem_map] at hp
        obtain ⟨Q,hQ,hvQ⟩ := hp
        have hlen : (U.erase v).length = n := by
          simpa [h] using (List.length_erase_of_mem hv)
        obtain ⟨hperm,hchain⟩ := (ih v (U.erase v) Q hlen).mp hQ
        subst P
        exact ⟨(hperm.cons v).trans (List.perm_cons_erase hv).symm,
          List.isChain_cons_cons.mpr ⟨hadj,hchain⟩⟩
      next => contradiction
    · rintro ⟨hP,hchain⟩
      cases P with
      | nil => simpa [h] using hP.length_eq
      | cons v Q =>
        have hv : v ∈ U := hP.mem_iff.mp (by simp)
        have hlen : (U.erase v).length = n := by
          simpa [h] using (List.length_erase_of_mem hv)
        have hQ : Q.Perm (U.erase v) :=
          (hP.trans (List.perm_cons_erase hv)).cons_inv
        obtain ⟨hadj,hchain⟩ := List.isChain_cons_cons.mp hchain
        rw [paths, List.mem_flatMap]
        refine ⟨v,hv,?_⟩
        rw [ite_eq_left hadj, List.mem_map]
        exact ⟨Q,(ih v _ _ hlen).mpr ⟨hQ,hchain⟩,rfl⟩

theorem nodup_paths (n : Nat) (u : α) (U : List α) (h : U.Nodup) :
    (paths Adj n u U).Nodup := by
  induction n generalizing u U with
  | zero =>
    unfold paths
    split <;> simp
  | succ n ih =>
    rw [paths, List.nodup_flatMap]
    constructor
    · intro v hv
      split
      next =>
        apply List.Nodup.map
        · intro a b heq
          exact (List.cons.inj heq).2
        · exact ih v _ (h.erase v)
      next => simp
    · apply List.Pairwise.imp_of_mem (l := U) _ h
      intro v w _ _ hne
      simp only [Function.onFun]
      split
      next =>
        split
        next =>
          rw [List.disjoint_left]
          intro P hp hq
          obtain ⟨Pv,_,rfl⟩ := List.mem_map.mp hp
          obtain ⟨Qw,_,heq⟩ := List.mem_map.mp hq
          exact hne (List.cons.inj heq).1.symm
        next => simp
      next => simp

def terminal (u : α) : List α → α
  | [] => u
  | v::L => terminal v L

/-- Continuations after the fixed directed edge u to v that close to u. -/
def fiber (u v : α) (U : List α) : List (List α) :=
  if Adj u v then
    (paths Adj U.length v U).filter (fun L => decide (Adj (terminal v L) u))
  else []

/-- A literal rooted traversal: full residual permutation, adjacency throughout,
and an edge from the final vertex back to the root. -/
def RootedHamilton (u v : α) (U L : List α) : Prop :=
  L.Perm U ∧ List.IsChain Adj (u :: v :: L) ∧ Adj (terminal v L) u

theorem mem_fiber (u v : α) (U L : List α) :
    L ∈ fiber Adj u v U ↔ RootedHamilton Adj u v U L := by
  unfold fiber RootedHamilton
  rw [List.isChain_cons_cons]
  by_cases h : Adj u v
  · simp [h, List.mem_filter, mem_paths Adj _ _ _ _ rfl, and_assoc]
  · simp [h]

theorem nodup_fiber (u v : α) (U : List α) (h : U.Nodup) :
    (fiber Adj u v U).Nodup := by
  unfold fiber
  split
  · exact (nodup_paths Adj _ _ _ h).filter _
  · simp

/-- A count-only DFS; no traversal lists need be materialized. -/
def dfs (root : α) : Nat → α → List α → Nat
  | 0, u, U => if U.isEmpty && decide (Adj u root) then 1 else 0
  | n+1, u, U => (U.map fun v =>
      if Adj u v then dfs root n v (U.erase v) else 0).sum

theorem filtered_paths_length_eq_dfs (root : α) (n : Nat) (u : α) (U : List α) :
    ((paths Adj n u U).filter (fun L => decide (Adj (terminal u L) root))).length
      = dfs Adj root n u U := by
  induction n generalizing u U with
  | zero =>
    cases U <;> by_cases h : Adj u root <;> simp [paths, dfs, terminal, h]
  | succ n ih =>
    simp only [paths, dfs, List.filter_flatMap, List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    by_cases h : Adj u v
    · simp only [ite_eq_left h, List.filter_map, List.length_map]
      exact ih v _
    · simp [h]

theorem fiber_length_eq_dfs (u v : α) (U : List α) :
    (fiber Adj u v U).length =
      if Adj u v then dfs Adj u U.length v U else 0 := by
  simp only [fiber]
  split
  · apply filtered_paths_length_eq_dfs
  · rfl

/-- Whole-vertex formulation, so the first two labels are not part of the suffix. -/
def RootedOn (u v : α) (V L : List α) : Prop :=
  (u :: v :: L).Perm V ∧ List.IsChain Adj (u :: v :: L) ∧ Adj (terminal v L) u

theorem mem_fiber_on (u v : α) (V L : List α) (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) :
    L ∈ fiber Adj u v ((V.erase u).erase v) ↔ RootedOn Adj u v V L := by
  have hv' : v ∈ V.erase u := (List.mem_erase_of_ne hne.symm).mpr hv
  have hV : V.Perm (u :: v :: (V.erase u).erase v) :=
    (List.perm_cons_erase hu).trans ((List.perm_cons_erase hv').cons u)
  rw [mem_fiber]
  constructor
  · rintro ⟨hQ,hChain,hClose⟩
    exact ⟨((hQ.cons v).cons u).trans hV.symm,hChain,hClose⟩
  · rintro ⟨hQ,hChain,hClose⟩
    exact ⟨((hQ.trans hV).cons_inv).cons_inv,hChain,hClose⟩

/-- The finite index set of the algorithm is equivalent to the declarative
subtype of rooted Hamilton traversals, not just surjective onto it. -/
noncomputable def rootedOnEquiv (u v : α) (V : List α)
    (hV : V.Nodup) (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) :
    Fin (fiber Adj u v ((V.erase u).erase v)).length ≃ {L : List α // RootedOn Adj u v V L} := by
  let L₀ := fiber Adj u v ((V.erase u).erase v)
  have hL : L₀.Nodup := nodup_fiber Adj u v _ ((hV.erase u).erase v)
  let f : Fin L₀.length → {L : List α // RootedOn Adj u v V L} := fun i =>
    ⟨L₀.get i, (mem_fiber_on Adj u v V _ hu hv hne).mp (List.get_mem _ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have hh : L₀.get a = L₀.get b := congrArg Subtype.val h
    exact Fin.ext ((hL.getElem_inj_iff).mp hh)
  · rintro ⟨L,hL⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_fiber_on Adj u v V L hu hv hne).mpr hL)
    exact ⟨i, Subtype.ext hi⟩

#print axioms rootedOnEquiv

#print axioms fiber_length_eq_dfs

#print axioms mem_fiber
#print axioms nodup_fiber
end HamiltonFiberListSpec
