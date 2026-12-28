import MathProofs.HasseJump.CliqueTerm
import Mathlib.Data.List.ProdSigma

/-! # Finite keys for finding expressions

A key contains the current partial colouring and a Boolean matrix of
ordered pairs still to be joined. Vertices outside the support have no
colour. This matters when replacing a union with an empty operand.
-/

namespace HasseJump.Clique.Search
open Term

abbrev Future (K : Type) := K × K → Bool
abbrev Key (V K : Type) := (V → Option K) × Future K

variable {A B V K : Type}

private def functions [DecidableEq A] (b : B) (bs : List B) : List A → List (A → B)
  | [] => [fun _ => b]
  | x :: xs => (functions b bs xs).flatMap fun f =>
      bs.map fun v y => if y = x then v else f y

private theorem functions_length [DecidableEq A] (b : B) (bs : List B) (xs : List A) :
    (functions b bs xs).length = bs.length ^ xs.length := by
  induction xs with
  | nil => simp [functions]
  | cons x xs ih =>
    rw [functions,List.length_cons,pow_succ,← ih]
    generalize functions b bs xs = fs
    induction fs with
    | nil => simp
    | cons f fs h => simp [h,Nat.add_mul,Nat.add_comm]

private theorem functions_cover [DecidableEq A] (b : B) (bs : List B) (all : ∀ v, v ∈ bs)
    (xs : List A) (f : A → B) :
    ∃ g ∈ functions b bs xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,all _,rfl⟩⟩,?_⟩
    intro y hy
    split
    · next h => rw [h]
    · next h => exact e _ ((List.mem_cons.mp hy).resolve_left h)

def capacity (n k : ℕ) := (k+1)^n * 2^(k*k)

variable [DecidableEq V] [DecidableEq K]

def keys (xs : List V) (ks : List K) : List (Key V K) :=
  functions none (none :: ks.map some) xs ×ˢ functions false [false,true] (ks ×ˢ ks)

theorem keys_length (xs : List V) (ks : List K) :
    (keys xs ks).length = capacity xs.length ks.length := by
  simp only [keys,List.length_product,functions_length,List.length_cons,List.length_nil,
    List.length_map,capacity]

theorem mem_keys {xs : List V} {ks : List K} (all : ∀ x, x ∈ xs) (labels : ∀ i, i ∈ ks)
    (a : Key V K) : a ∈ keys xs ks := by
  obtain ⟨c,hc,ec⟩ := functions_cover none (none :: ks.map some)
    (by intro i; cases i <;> simp [labels]) xs a.1
  obtain ⟨f,hf,ef⟩ := functions_cover false [false,true]
    (by intro i; cases i <;> simp) (ks ×ˢ ks) a.2
  have u : c = a.1 := funext fun x => ec x (all x)
  have v : f = a.2 := funext fun p => ef p (List.mem_product.mpr ⟨labels _,labels _⟩)
  subst c f
  exact List.mem_product.mpr ⟨hc,hf⟩

def stamp (t : Term V K) (x : V) := if x ∈ t.verts then some (t.color x) else none

/-- The new representative is on the right. -/
structure Same (t u : Term V K) : Prop where
  support : u.verts = t.verts
  colors : ∀ x ∈ t.verts, u.color x = t.color x

variable {l r t u a b : Term V K}

theorem stamp_eq : stamp u = stamp t ↔ Same t u := by
  constructor
  · intro e
    have h : u.verts = t.verts := by
      ext x
      have c := congrFun e x
      by_cases p : x ∈ u.verts <;> by_cases q : x ∈ t.verts <;>
        simp [stamp,p,q] at c ⊢
    refine ⟨h,fun x hx => ?_⟩
    simpa [stamp,h,hx] using congrFun e x
  · intro h
    funext x
    by_cases p : x ∈ t.verts
    · simp [stamp,h.support,p,h.colors x p]
    · simp [stamp,h.support,p]

theorem Same.paint (h : Same t u) (i j : K) : Same (.paint i j t) (.paint i j u) :=
  ⟨h.support,fun x hx => congrArg (recode i j) (h.colors x hx)⟩

theorem Same.link (h : Same t u) (i j : K) : Same (.link i j t) (.link i j u) :=
  ⟨h.support,h.colors⟩

theorem Same.fork (hl : Same l a) (hr : Same r b) : Same (.fork l r) (.fork a b) := by
  refine ⟨by rw [verts,verts,hl.support,hr.support],?_⟩
  intro x hx
  rw [color,color,hl.support]
  by_cases h : x ∈ l.verts
  · simp [h,hl.colors x h]
  · have m := (Finset.mem_union.mp hx).resolve_left h
    simp [h,hr.colors x m]

end HasseJump.Clique.Search
