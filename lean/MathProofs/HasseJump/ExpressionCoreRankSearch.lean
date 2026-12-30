import MathProofs.HasseJump.ExpressionCoreRankList
import MathProofs.HasseJump.FlatPalette

/-! # Unrestricted shortest synthesis by binary cut rank

At palette j it suffices to list every side of undirected cut rank
at most j. This remains true for directed expressions. The directory
is recomputed at each guess, so no larger rank ever has to be paid for.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (seek seek_spec)
open Exterior (Listed Guided AdmitsOn trial wins)
open Profiles (target width)
open Probe (cutRank)

variable {p : Poset} {j : ℕ} {d : Bool} {t : Term (Fin p.code.N) (Fin j)}

def Low (p : Poset) (j : ℕ) (S : Finset (Fin p.code.N)) :=
  cutRank (target false p) S ≤ j

theorem context_low (h : t.Context false (target false p)) : Guided (Low p j) t := by
  have root (u : Term (Fin p.code.N) (Fin j)) (ctx : u.Context false (target false p)) :
      Low p j u.verts :=
    (Probe.rank_le_load _ _).trans (Cuts.twins_bound ctx.outside)
  induction t with
  | empty i => exact root _ h
  | leaf x i => exact root _ h
  | paint _ _ _ ih => exact ih h.paint
  | link _ _ _ ih => exact ih h.link
  | fork l r il ir => exact ⟨root _ h,il h.left,ir h.right⟩

theorem low (h : t.Presents d (target d p)) : Guided (Low p j) t := by
  apply context_low
  apply Term.Presents.context
  cases d
  · exact h
  · exact Flat.forget h

theorem all_guided (h : t.Presents d (target d p)) :
    Guided (Listed (directory p j)) t :=
  (low h).mono fun S m => ((directory_spec p j).2.2 S).mpr m

variable (d p j)

theorem admits : AdmitsOn d p (directory p j) j ↔ width d p ≤ j := by
  refine ⟨fun hit => hit.lower,fun le => ?_⟩
  obtain ⟨u,m⟩ := ((Profiles.original_spec d p).2.1 _).mpr le
  exact ⟨u,all_guided m,m⟩

def succeeds := wins d p (directory p j) j

theorem succeeds_iff : succeeds d p j = true ↔ width d p ≤ j :=
  (Exterior.wins_iff _ _ _ _).trans (admits d p j)

def first := seek (succeeds d p) (p.code.N+1) 0

theorem first_eq : first d p = width d p := by
  obtain ⟨a,b⟩ := seek_spec (succeeds d p) (p.code.N+1) 0 (width d p) (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact (Profiles.original_spec d p).1)
    ((succeeds_iff d p _).mpr le_rfl)
  exact Nat.le_antisymm a ((succeeds_iff d p _).mp b)

def optimalList := directory p (first d p)

theorem optimal_length : (optimalList d p).length = mass p (width d p) := by
  rw [optimalList,first_eq]
  exact (directory_spec _ _).2.1

def discover : Source := (first d p,p.code.N,(trial d p (optimalList d p) (first d p)).getD 0 [])

theorem discover_spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      discover d p = source t ∧ (named t).length ≤ horizon p.code.N ∧
      ∀ u : Term (Fin p.code.N) (Fin (width d p)), u.Presents d (target d p) →
        t.nodes ≤ u.nodes := by
  obtain ⟨u,m,_,eq,sz,best⟩ := Exterior.shortest d p ((admits d p (width d p)).mpr le_rfl)
  refine ⟨u,m,?_,sz,fun v hv => best v (all_guided hv) hv⟩
  rw [discover,optimalList,first_eq,eq]
  rfl

end HasseJump.Clique.Search.Cores.Traces
