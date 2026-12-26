import MathProofs.HasseJump.CliqueTerm
import Mathlib.Data.List.ProdSigma

/-! # Compiling label operations into ordinary unary instructions

Idempotence allows simultaneous recolouring in any order, even if a name
occurs twice in the scan. Directed rectangles are added one pair at a time.
-/

namespace HasseJump.Clique.Term

variable {V K : Type}

def links : List (K × K) → Term V K → Term V K
  | [], t => t
  | p :: ps, t => link p.1 p.2 (links ps t)

theorem nodes_links (ps : List (K × K)) (t : Term V K) :
    (links ps t).nodes = t.nodes + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [links,nodes,ih,List.length_cons,Nat.add_assoc]

variable [DecidableEq K]

def paints (f : K → K) : List K → Term V K → Term V K
  | [], t => t
  | i :: ks, t =>
    let u := paints f ks t
    if i = f i then u else paint i (f i) u

theorem nodes_paints (f : K → K) (ks : List K) (t : Term V K) :
    (paints f ks t).nodes ≤ t.nodes + ks.length := by
  induction ks with
  | nil => exact le_rfl
  | cons i ks ih =>
    simp only [paints,List.length_cons]
    split
    · omega
    · rw [nodes]
      omega

variable [DecidableEq V]

structure Repaint (t u : Term V K) (f : K → K) : Prop where
  valid : u.Valid
  support : u.verts = t.verts
  colors : ∀ x, u.color x = f (t.color x)
  arcs : ∀ x y, u.edge true x y ↔ t.edge true x y

theorem paint_scan (f : K → K) (idem : ∀ i, f (f i) = f i)
    (ks : List K) (t : Term V K) (ok : t.Valid) :
    Repaint t (paints f ks t) (fun a => if a ∈ ks then f a else a) := by
  induction ks with
  | nil =>
    refine ⟨ok,rfl,?_,fun _ _ => Iff.rfl⟩
    intro x
    simp [paints]
  | cons i ks ih =>
    by_cases e : i = f i
    · simp only [paints,ite_eq_left e]
      refine ⟨ih.valid,ih.support,?_,ih.arcs⟩
      intro x
      rw [ih.colors]
      by_cases eq : t.color x = i
      · simp [eq,← e]
      · simp [eq]
    · simp only [paints,ite_eq_right e]
      refine ⟨ih.valid,ih.support,?_,ih.arcs⟩
      intro x
      rw [color,ih.colors]
      by_cases h : t.color x ∈ ks
      · have ne : f (t.color x) ≠ i := by
          intro hfi
          exact e (hfi.symm.trans ((idem _).symm.trans (congrArg f hfi)))
        simp [recode,h,ne]
      · simp only [h,ite_false,List.mem_cons,or_false]
        by_cases eq : t.color x = i
        · simp [recode,eq]
        · simp [recode,eq]

theorem paints_spec (f : K → K) (idem : ∀ i, f (f i) = f i)
    (ks : List K) (all : ∀ a, a ∈ ks) (t : Term V K) (ok : t.Valid) :
    Repaint t (paints f ks t) f := by
  simpa only [all,ite_true] using paint_scan f idem ks t ok

structure Added (t u : Term V K) (ps : List (K × K)) : Prop where
  valid : u.Valid
  support : u.verts = t.verts
  colors : ∀ x, u.color x = t.color x
  arcs : ∀ x y, u.edge true x y ↔ t.edge true x y ∨ (t.color x,t.color y) ∈ ps

theorem links_spec (ps : List (K × K)) (ne : ∀ p ∈ ps, p.1 ≠ p.2)
    (t : Term V K) (ok : t.Valid) : Added t (links ps t) ps := by
  induction ps with
  | nil =>
    refine ⟨ok,rfl,fun _ => rfl,?_⟩
    intro x y
    simp [links]
  | cons p ps ih =>
    have prev := ih (fun q hq => ne q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨prev.valid,ne p List.mem_cons_self⟩,prev.support,prev.colors,?_⟩
    intro x y
    rcases p with ⟨a,b⟩
    simp only [links,edge,prev.arcs,rect,prev.colors,List.mem_cons,Prod.mk.injEq,
      Bool.true_eq_false,false_and,or_false]
    tauto

end HasseJump.Clique.Term
