import MathProofs.HasseJump.ExpressionProbeBatch
import MathProofs.HasseJump.ExpressionProbeOrder

/-! # A depth-first implementation on lists of natural numbers

A pending job contains only a region and its tests. A completed leaf
contributes its name to the accumulating permutation. After exhaustion
the transition is the identity, including on an initially empty order.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset
open Cuts.Numeric (code code_length inside takeIn takeOut)

abbrev Job := List ℕ × List ℕ
abbrev Stack := List Job × List ℕ

def merge (n : ℕ) (s t : List ℕ) :=
  Frontier.listing (List.range n) (s ++ t).toFinset

def dropOne (n : ℕ) (s t : List ℕ) : Job × Job :=
  let v := [s.getD 0 0]
  ((v,[]),(takeOut s v,merge n v t))

def children (n : ℕ) (s t : List ℕ) (a : Raw) : Job × Job :=
  let l := takeIn s a.1
  let r := takeOut s a.1
  let u := merge n (takeIn t a.1) a.2.1
  let w := merge n (takeOut t a.1) a.2.2
  if 2 ≤ t.length then
    if l.length = 0 then dropOne n s w else
    if r.length = 0 then dropOne n s u else ((l,u),(r,w))
  else dropOne n s t

def top (z : Stack) := z.1.getD 0 (([],[]) : Job)

def advance (n : ℕ) (z : Stack) (a : Raw) : Stack :=
  let j := top z
  let pair := children n j.1 j.2 a
  if z.1.length = 0 then z else
  if j.1.length ≤ 1 then (z.1.tail,z.2 ++ j.1) else
    (pair.1 :: pair.2 :: z.1.tail,z.2)

def tick (f : Service) (p : Poset) (z : Stack) :=
  advance p.code.N z (chooseCut f (p,(top z).2))

def seed (p : Poset) : Stack := ([(List.range p.code.N,[])],[])

def ticks (p : Poset) := 2*p.code.N+1

variable {n : ℕ}

def job (S T : Finset (Fin n)) : Job := (code S,code T)

def jobs (d : Division (Fin n)) := (job d.left d.first,job d.right d.second)

theorem merge_eq (S T : Finset (Fin n)) :
    merge n (code S) (code T) = code (S ∪ T) := by
  rw [merge,← List.map_coe_finRange_eq_range,Frontier.listing,List.filter_map,
    code (S ∪ T),Frontier.Exact.row,Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,decide_eq_true_eq,List.mem_toFinset,List.mem_append,inside,mem_union]

private theorem singleton_code (v : Fin n) : code {v} = [v.val] := by
  have len := code_length ({v} : Finset (Fin n))
  rw [card_singleton] at len
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp len
  have m := (inside {v} v).mpr (mem_singleton_self v)
  rw [e,List.mem_singleton] at m
  exact e.trans (congrArg (fun y => [y]) m.symm)

theorem drop_eq {S : Finset (Fin n)} (big : 2 ≤ S.card) (T : Finset (Fin n)) :
    dropOne n (code S) (code T) = jobs (peel S T) := by
  unfold peel
  cases e : Frontier.Exact.row S with
  | nil =>
    have := Frontier.Exact.row_length S
    rw [e,List.length_nil] at this
    omega
  | cons v xs =>
    have head : (code S).getD 0 0 = v.val := by
      simp only [code,e,List.map_cons,List.getD_cons_zero]
    have right : S ∩ (univ \ {v}) = S \ {v} := by ext; simp
    have empty : code (∅ : Finset (Fin n)) = [] := List.length_eq_zero_iff.mp
      (by rw [code_length,card_empty])
    dsimp only [dropOne,jobs,job]
    rw [head,← singleton_code v,(project_code S {v}).2,right,merge_eq,singleton_union,empty]

theorem children_eq {ask : Finder} {f : Service} (h : Implements f ask) (p : Poset)
    {S : Finset (Fin p.code.N)} (big : 2 ≤ S.card) (T : Finset (Fin p.code.N)) :
    children p.code.N (code S) (code T) (chooseCut f (p,code T)) =
      jobs (divide (ask p) S T) := by
  rw [chooseCut_eq h]
  obtain ⟨si,so⟩ := project_code S (query (ask p) T).side
  obtain ⟨ti,tu⟩ := project_code T (query (ask p) T).side
  dsimp only [children,encode,divide,cut]
  simp only [si,so,ti,tu,code_length,merge_eq,card_eq_zero]
  split
  · split
    · exact drop_eq big _
    · split
      · exact drop_eq big _
      · rfl
  · exact drop_eq big _

end HasseJump.Clique.Search.Probe.Numeric
