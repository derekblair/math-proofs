import MathProofs.HasseJump.BagLeafNumbered
import MathProofs.HasseJump.CertificateCost

/-! # Computing the ordered rule table from coded cells -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
open HasseTreedepth Param Interior

variable {A X : Type} {same : X × X → Bool} {check : A × X × List X → Bool}

def address (same : X × X → Bool) (L : List X) (v : X) :=
  (L.map fun x => (same (x,v)).toNat).idxOf 1

def family (L : List X) :=
  [] :: (L.map (fun x => [x]) ++ L.flatMap fun x => L.map fun y => [x,y])

def makeLine (same : X × X → Bool) (check : A × X × List X → Bool)
    (q : A × List X) (v : X) : Line :=
  (address same q.2 v, ((family q.2).filter fun k => check (q.1,v,k)).map
    fun xs => xs.map (address same q.2))

def make (same : X × X → Bool) (check : A × X × List X → Bool) (q : A × List X) :=
  q.2.map (makeLine same check q)

variable {n : ℕ} {c : Config n} {L : List (Cell n)} {f : Cell n → X} {a : A}

def childrenOf (f : Cell n → X) : Kids (Cell n) → List X
  | .stop => []
  | .one x => [f x]
  | .two x y => [f x,f y]

/-- Only the actual comparisons and tests issued by this compilation
have to be correct. The complexity bound applies on arbitrary data. -/
structure Correct (c : Config n) (L : List (Cell n)) (f : Cell n → X) (a : A)
    (same : X × X → Bool) (check : A × X × List X → Bool) : Prop where
  eq : ∀ x ∈ L, ∀ y, same (f x,f y) = true ↔ x = y
  rule : ∀ v ∈ L, ∀ k ∈ options L, check (a,f v,childrenOf f k) = test c v k

theorem address_eq (h : ∀ x ∈ L, ∀ y, same (f x,f y) = true ↔ x = y) (v : Cell n) :
    address same (L.map f) (f v) = L.idxOf v := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have t := ih fun y hy => h _ (List.mem_cons_of_mem _ hy)
    unfold address at t ⊢
    rw [List.map_cons,List.map_cons]
    by_cases e : x = v
    · subst x
      rw [(h _ List.mem_cons_self _).mpr rfl,Bool.toNat_true,List.idxOf_cons_self,
        List.idxOf_cons_self]
    rw [Bool.eq_false_iff.mpr (mt (h _ List.mem_cons_self _).mp e),Bool.toNat_false,
      List.idxOf_cons_ne _ (show (0 : ℕ) ≠ 1 by decide),List.idxOf_cons_ne _ e,t]

theorem family_eq (L : List (Cell n)) (f : Cell n → X) :
    family (L.map f) = (options L).map (childrenOf f) := by
  simp [family,options,List.map_flatMap,List.flatMap_map,Function.comp_def,childrenOf]

theorem makeLine_eq (h : Correct c L f a same check) {v : Cell n} (m : v ∈ L) :
    makeLine same check (a,L.map f) (f v) = line (system c L) (fun x => L.idxOf x) v := by
  apply Prod.ext (address_eq h.eq v)
  change (((family (L.map f)).filter (fun k => check (a,f v,k))).map
    (fun xs => xs.map (address same (L.map f)))) =
    ((options L).filter (test c v)).map (children (fun x => L.idxOf x))
  rw [family_eq]
  have testEq := h.rule v m
  generalize options L = K at testEq ⊢
  induction K with
  | nil => rfl
  | cons k ks ih =>
    have e := ih fun j hj => testEq _ (List.mem_cons_of_mem _ hj)
    have tag : (childrenOf f k).map (address same (L.map f)) =
        children (fun x => L.idxOf x) k := by
      cases k <;> simp [childrenOf,children,address_eq h.eq]
    rw [List.map_cons,List.filter_cons,List.filter_cons,testEq k List.mem_cons_self]
    split <;> simp only [List.map_cons,tag,e]

theorem make_eq (h : Correct c L f a same check) : make same check (a,L.map f) = compile c L := by
  change (L.map f).map _ = L.map _
  rw [List.map_map]
  exact List.map_congr_left fun _ m => makeLine_eq h m

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
