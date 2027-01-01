import MathProofs.HasseJump.ForkCost

/-! # Ordered separator search under an injective change of vertex names -/
namespace HasseJump.Frontier.Transport
open Finset Residual
variable {V U : Type} [DecidableEq V] [DecidableEq U] (f : V ↪ U)

def edge := Prod.map f f

theorem erase (E : Network V) (e : V × V) :
    (E.map (edge f)).erase (edge f e) = (E.erase e).map (edge f) := by
  have inj : Function.Injective (edge f) := Function.Injective.prodMap f.injective f.injective
  induction E with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = e
    · simp [h]
    · simp [inj.eq_iff,h,ih]

theorem toSet (l : List V) : (l.map f).toFinset = l.toFinset.map f := by
  ext
  simp

def result : Finset V ⊕ (V × Network V) → Finset U ⊕ (U × Network U)
  | .inl C => .inl (C.map f)
  | .inr (x,E) => .inr (f x,E.map (edge f))

theorem grow_map (Q : Finset V) (n : ℕ) (E : Network V) (R : List V) :
    grow (Q.map f) n (E.map (edge f)) (R.map f) = result f (grow Q n E R) := by
  induction n generalizing E R with
  | zero => simp [grow,result,toSet]
  | succ n ih =>
    have cross : crosses (R.toFinset.map f) ∘ edge f = crosses R.toFinset := by
      funext e
      simp [crosses,edge]
    rw [grow,grow]
    simp only [List.find?_map,toSet,cross,Function.comp_def,mem_map']
    cases R.find? (fun x => decide (x ∈ Q)) with
    | some x => rfl
    | none =>
      cases E.find? (crosses R.toFinset) with
      | none => rfl
      | some e =>
        simp only [Option.map_some,Option.map_none,erase]
        rw [show (edge f e).2 :: R.map f = (e.2 :: R).map f from rfl,ih]
        cases grow Q n (E.erase e) (e.2 :: R) with
        | inl => rfl
        | inr p =>
          obtain ⟨x,F⟩ := p
          by_cases h : x = e.2 <;> simp [result,edge,h]
          rfl

theorem cut_map (P : List V) (Q : Finset V) (n : ℕ) (E : Network V) :
    cut (P.map f) (Q.map f) n (E.map (edge f)) = (cut P Q n E).map f := by
  induction n generalizing E with
  | zero => simp [cut]
  | succ n ih =>
    rw [cut,cut,List.length_map,grow_map]
    cases grow Q (E.length+1) E P with
    | inl => rfl
    | inr p => exact ih p.2


theorem listed_map (xs : List V) (D : Finset V) :
    listing (xs.map f) (D.map f) = (listing xs D).map f := by
  simp [listing,List.filter_map,Function.comp_def]

def port : V × Bool ↪ U × Bool := f.prodMap (Function.Embedding.refl Bool)

variable (xs : List V) (G : V → V → Prop) (H : U → U → Prop)
  [DecidableRel G] [DecidableRel H] (rel : ∀ x y, H (f x) (f y) ↔ G x y)

include rel in
theorem net (k : ℕ) (D : Finset V) :
    network (xs.map f) H k (D.map f) =
      (network xs G k D).map (edge (port f)) := by
  have pairs (l : List V) : l.map f ×ˢ xs.map f = (l ×ˢ xs).map (edge f) := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.product_cons,ih,List.map_map,Function.comp_def,edge]
  unfold network links
  rw [pairs,listed_map]
  simp [List.filter_map,edge,port,Function.comp_def,rel,List.map_flatten]

def sets (p : Finset V × Finset V) := (p.1.map f,p.2.map f)
def lists (p : List V × List V) := (p.1.map f,p.2.map f)

include rel in
theorem trial (k : ℕ) (D W : Finset V) (p : List V × List V) :
    terminalTrial (xs.map f) H k (D.map f) (W.map f) (lists f p) =
      sets f (terminalTrial xs G k D W p) := by
  have s (A : Finset V) : sinks (A.map f) = (sinks A).map (port f) := by
    ext
    simp [sinks,port]
  have t (A : Finset V) : terminals (xs.map f) (A.map f) = (terminals xs A).map (port f) := by
    rw [terminals,listed_map,terminals,List.map_map,List.map_map]
    rfl
  simp only [terminalTrial,lists,toSet,← map_sdiff,s,t,net f xs G H rel,cut_map,sets]
  generalize cut (V := V × Bool) _ _ _ _ = C
  have m (x : V) (b : Bool) : (f x,b) ∈ C.map (port f) ↔ (x,b) ∈ C :=
    mem_map' (f := port f) (a := (x,b))
  apply Prod.ext <;> ext y <;> simp only [deleted,kept,mem_filter,mem_map]
  all_goals grind


include rel in
theorem valid (k : ℕ) (D W : Finset V) (q : Finset V × Finset V) :
    good H k (D.map f) (W.map f) (sets f q) = good G k D W q := by
  apply Bool.eq_iff_iff.mpr
  simp only [good,sets,decide_eq_true_eq,← map_sdiff,← map_inter,map_subset_map,card_map,Finset.forall_mem_map,mem_map',rel]

omit [DecidableEq V] [DecidableEq U] in
theorem assign (l : List V) :
    assignments (l.map f) = (assignments l).map (lists f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,assignments,ih,List.map_append,List.map_map]
    rfl

include rel in
theorem terminal (k : ℕ) (D W : Finset V) :
    terminalCut (xs.map f) H k (D.map f) (W.map f) =
      sets f (terminalCut xs G k D W) := by
  have step (p : List V × List V) :
      tryPattern (xs.map f) H k (D.map f) (W.map f) (lists f p) =
        (tryPattern xs G k D W p).map (sets f) := by
    simp only [tryPattern,trial f xs G H rel,valid f G H rel]
    simp only [lists,List.length_map,card_map]
    split <;> simp
  unfold terminalCut patterns
  rw [listed_map,assign]
  generalize assignments _ = ps
  induction ps with
  | nil => simp [sets]
  | cons p ps ih =>
    rw [List.map_cons,List.findSome?_cons,List.findSome?_cons,step]
    cases tryPattern xs G k D W p with
    | none => exact ih
    | some => rfl


theorem marks_map (k : ℕ) (D B : Finset V) :
    marks (xs.map f) k (D.map f) (B.map f) = (marks xs k D B).map f := by
  simp only [marks,← map_sdiff,listed_map,card_map,← List.map_take,toSet,map_union]

end HasseJump.Frontier.Transport
