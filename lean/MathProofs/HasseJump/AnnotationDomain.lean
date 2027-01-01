import MathProofs.HasseJump.AnnotationBook

/-! # Constructing the two finite domains by list operations

The final removal of duplicates gives addresses in a concrete ordering.
All generation is independent of the input graph and the named tape.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Finset
attribute [local instance] rawFintype

structure Domain (A : Type) where
  xs : List A
  full : ∀ a, a ∈ xs

namespace Domain
variable {A B : Type}

def pair (a : Domain A) (b : Domain B) : Domain (A × B) :=
  ⟨a.xs.product b.xs,fun z => List.mem_product.mpr ⟨a.full _,b.full _⟩⟩

def onto (a : Domain A) (f : A → B) (sur : Function.Surjective f) : Domain B :=
  ⟨a.xs.map f,by
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact List.mem_map.mpr ⟨x,a.full _,rfl⟩⟩

def bools : Domain Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

def colours (k : ℕ) : Domain (Fin k) := ⟨List.finRange k,by simp⟩

variable [DecidableEq A]

def subsets : List A → List (Finset A)
  | [] => [∅]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (insert x)

theorem covered (xs : List A) (s : Finset A) (h : ∀ x ∈ s, x ∈ xs) :
    s ∈ subsets xs := by
  induction xs generalizing s with
  | nil =>
    have e : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      simpa using h x hx
    simp [e,subsets]
  | cons a xs ih =>
    rw [subsets,List.mem_append]
    by_cases m : a ∈ s
    · right
      refine List.mem_map.mpr ⟨s.erase a,ih _ ?_,insert_erase m⟩
      intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      exact (List.mem_cons.mp (h x mem)).resolve_left ne
    · left
      refine ih _ fun x hx => (List.mem_cons.mp (h x hx)).resolve_left ?_
      exact fun e => m (e ▸ hx)

def sets (a : Domain A) : Domain (Finset A) :=
  ⟨subsets a.xs,fun s => covered _ s (fun x _ => a.full x)⟩

def raws (a : Domain A) : Domain (Raw A) :=
  let pairs := (a.pair a).sets
  (a.sets.pair (pairs.pair (pairs.pair pairs))).onto
    (fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩)
    (fun s => ⟨(s.used,s.apart,s.arcs,s.chosen),rfl⟩)

def unique (a : Domain A) := a.xs.dedup

theorem mem (a : Domain A) (x : A) : x ∈ a.unique := by
  simp only [unique,List.mem_dedup,a.full]

def addr (a : Domain A) (x : A) := a.unique.idxOf x

theorem inj (a : Domain A) : Function.Injective a.addr :=
  fun x _ e => (List.idxOf_inj (a.mem x)).mp e

theorem lookup (a : Domain A) (f : A → B) (x : A) (d : B) :
    (a.unique.map f).getD (a.addr x) d = f x := by
  rw [addr,getD_map _ _ (idxOf_lt_length (a.mem x)),List.getElem_idxOf]

theorem codes [Fintype A] (a : Domain A) :
    Copies a.addr univ.toList (a.unique.map a.addr) := by
  have all : a.unique.toFinset = univ := by ext x; simp [a.mem]
  have nd : a.unique.Nodup := List.nodup_dedup _
  intro t
  rw [List.map_map,← List.sum_toFinset _ nd,
    ← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  change (∑ x ∈ a.unique.toFinset, t (a.addr x)) = _
  rw [all]

end Domain

def reports (k : ℕ) : Domain (Report (Fin k)) :=
  letI := ground.lift.eq (((Ports (Fin k) × Bool) × Bool) × Bool)
  letI := ground.lift.lift.eq ((Ports (Fin k) × Bool) × Bool)
  letI := ground.lift.lift.lift.eq (Ports (Fin k) × Bool)
  let u := (Domain.colours k).pair (Domain.bools.pair Domain.bools)
  let v := u.pair Domain.bools
  let w := v.pair Domain.bools
  let x := w.pair Domain.bools
  let y := x.pair Domain.bools
  let d := x.raws.pair y.raws.sets
  let c := w.raws.pair d.sets
  let a := v.raws.pair c.sets
  (u.raws.pair a.sets).pair Domain.bools

def matrices (k : ℕ) : Domain (Panel (Fin k)) :=
  let u := Domain.colours k
  (u.pair u).sets.onto (fun s i j => decide ((i,j) ∈ s)) (by
    intro p
    refine ⟨univ.filter (fun z => p z.1 z.2 = true),?_⟩
    funext i j
    simp)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
