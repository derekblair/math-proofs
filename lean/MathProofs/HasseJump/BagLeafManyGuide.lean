import MathProofs.HasseJump.BagLeafManyDirectory

/-! # Composing arbitrary degrees along a supplied rooted guide

A site states its induced edge separation. Index the guide by the whole
region and outgoing adhesion so the incident scans agree on their types.
Zero inputs use the same scan, without a separate leaf oracle.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Discovery

variable {m n k : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n}
  {c : Scan m n} {v : Label m n} {out : List (Target n)} {t : Target n}
  {L : Fin m → List (Target n)} {s : Fin m → Target n}

abbrev Move (m n : ℕ) := (Fin m → Target n) × Label m n

def moves (c : Scan m n) (out : List (Target n)) (L : Fin m → List (Target n)) :
    List (Move m n) :=
  (vectors m L).flatMap fun s =>
    let pool := directory c.site.area out s
    let hit := roots c pool s
    (pool.filter fun v => decide (v ∈ hit)).map fun v => (s,v)

theorem mem_moves : (s,v) ∈ moves c out L ↔ (∀ i, s i ∈ L i) ∧ v ∈ solve c out s := by
  constructor
  · intro h
    obtain ⟨_,hs,u⟩ := List.mem_flatMap.mp h
    obtain ⟨_,p,eq⟩ := List.mem_map.mp u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨mem_vectors.mp hs,of_decide_eq_true (List.mem_filter.mp p).2⟩
  rintro ⟨a,b⟩
  have h : v ∈ directory c.site.area out s :=
    List.mem_toFinset.mp (contained (system c (directory c.site.area out s)) _
      (mem_filter.mp b).1)
  exact List.mem_flatMap.mpr ⟨s,mem_vectors.mpr a,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true b⟩,rfl⟩⟩

def offers (c : Scan m n) (out : List (Target n)) (L : Fin m → List (Target n)) :=
  ((moves c out L).map fun a => a.2.target).dedup

theorem mem_offers : t ∈ offers c out L ↔
    ∃ s v, (∀ i, s i ∈ L i) ∧ v ∈ solve c out s ∧ v.target = t := by
  rw [offers,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨⟨s,v⟩,h,rfl⟩
    exact ⟨s,v,(mem_moves.mp h).1,(mem_moves.mp h).2,rfl⟩
  rintro ⟨s,v,a,b,rfl⟩
  exact ⟨(s,v),mem_moves.mpr ⟨a,b⟩,rfl⟩

def pickMove (c : Scan m n) (out : List (Target n)) (L : Fin m → List (Target n))
    (t : Target n) (hit : t ∈ offers c out L) :
    {a : Move m n // (∀ i, a.1 i ∈ L i) ∧ a.2 ∈ solve c out a.1 ∧ a.2.target = t} := by
  let f := (moves c out L).filter fun a => decide (a.2.target = t)
  have ne : f ≠ [] := by
    obtain ⟨s,v,a,b,e⟩ := mem_offers.mp hit
    have h : (s,v) ∈ f := List.mem_filter.mpr ⟨mem_moves.mpr ⟨a,b⟩,decide_eq_true e⟩
    exact List.ne_nil_of_mem h
  have u := List.mem_filter.mp (List.head_mem ne)
  exact ⟨f.head ne,(mem_moves.mp u.1).1,(mem_moves.mp u.1).2,of_decide_eq_true u.2⟩

inductive Network (G : Fin n → Fin n → Bool) (k : ℕ) : Area n → Area n → Type where
  | node {m : ℕ} (a : Site m n) (price : Area n → ℕ) (out : List (Target n))
      (sep : Separated ⟨a,G,k,price⟩)
      (kids : ∀ i, Network G k (a.side i) (a.adh i)) : Network G k a.total a.out

def records : {U S : Area n} → Network G k U S → List (Target n)
  | _, _, .node a p out _ kids => offers ⟨a,G,k,p⟩ out (fun i => records (kids i))

/-- Each witness may use any finite local list with the indicated output
alphabet, independently at every node. -/
def Certificate : {U S : Area n} → Network G k U S → Target n → Prop
  | _, _, .node a p out _ kids, t =>
    ∃ s v pool, Listed pool out ∧ v ∈ roots ⟨a,G,k,p⟩ pool s ∧ v.target = t ∧
      ∀ i, Certificate (kids i) (s i)

theorem records_iff (d : Network G k U S) : t ∈ records d ↔ Certificate d t := by
  induction d generalizing t with
  | node a p out sep kids ih =>
    rw [records,mem_offers,Certificate]
    constructor
    · rintro ⟨s,v,h,b,e⟩
      obtain ⟨pool,ok,u⟩ := mem_solve.mp b
      exact ⟨s,v,pool,ok,u,e,fun i => (ih i).mp (h i)⟩
    rintro ⟨s,v,pool,ok,u,e,h⟩
    exact ⟨s,v,fun i => (ih i).mpr (h i),mem_solve.mpr ⟨pool,ok,u⟩,e⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
