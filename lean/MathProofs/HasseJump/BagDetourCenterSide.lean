import MathProofs.HasseJump.BagDetourCenter
import MathProofs.HasseJump.BagDetourSearch

/-! # One terminal near all contacts of a full component

Distances count edges and stay entirely inside A. The geometric inputs
are a diameter bound inside each bag, a short link between the contact
sets for each two separator vertices, and connectivity of each contact
set by short links. The thickened sets and the terminal are derived.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ}

/-- A walk in A of length at most the given budget. -/
inductive Short (G : Fin n → Fin n → Bool) (A : Area n) :
    Fin n → Fin n → ℕ → Prop where
  | stay {x d} : x ∈ A → Short G A x x d
  | step {x y z d} : x ∈ A → G x y = true → Short G A y z d → Short G A x z (d+1)

variable {G : Fin n → Fin n → Bool} {A L S : Area n} {x y z : Fin n} {d e r h : ℕ}

theorem Short.start (p : Short G A x y d) : x ∈ A := by
  cases p with
  | stay m => exact m
  | step m _ _ => exact m

theorem Short.mono (p : Short G A x y d) (le : d ≤ e) : Short G A x y e := by
  induction p generalizing e with
  | stay m => exact .stay m
  | step m edge _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .step m edge (@ih e (Nat.le_of_succ_le_succ le))

theorem Short.trans (p : Short G A x y d) (q : Short G A y z e) :
    Short G A x z (d+e) := by
  induction p with
  | stay _ => exact q.mono (Nat.le_add_left _ _)
  | @step x u y d m edge _ ih =>
    rw [show (d+1)+e = d+e+1 by omega]
    exact .step m edge (ih q)

theorem Short.flip (p : Short G A x y d) (sym : ∀ u v, G u v = G v u) :
    Short G A y x d := by
  induction p with
  | stay m => exact .stay m
  | @step x y z d m edge q ih =>
    have last : Short G A y x 1 := .step q.start ((sym y x).trans edge) (.stay m)
    exact ih.trans last

theorem Short.split (p : Short G A x y (d+e)) :
    ∃ z, Short G A x z d ∧ Short G A z y e := by
  induction d generalizing x with
  | zero =>
    rw [zero_add] at p
    exact ⟨x,.stay p.start,p⟩
  | succ d ih =>
    rw [Nat.succ_add] at p
    cases p with
    | stay m => exact ⟨_,.stay m,.stay m⟩
    | step m edge q =>
      obtain ⟨z,left,right⟩ := @ih _ q
      exact ⟨z,.step m edge left,right⟩

/-- Vertices outside A are isolated in this graph. -/
def confined (G : Fin n → Fin n → Bool) (A : Area n) (u v : Fin n) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G u v = true

def contacts (G : Fin n → Fin n → Bool) (A : Area n) (x : Fin n) : Area n :=
  A.filter fun u => G u x = true

open scoped Classical in
noncomputable def thick (G : Fin n → Fin n → Bool) (A L : Area n) (r : ℕ) : Area n :=
  A.filter fun v => ∃ u ∈ L, Short G A v u r

theorem mem_thick : x ∈ thick G A L r ↔ x ∈ A ∧ ∃ u ∈ L, Short G A x u r := by
  classical
  simp only [thick,mem_filter]

/-- A predicate closed under internal edges has the same value
at both ends of a short walk to a contact. -/
private theorem along {P : Fin n → Prop}
    (closed : ∀ u ∈ thick G A L r, ∀ v ∈ thick G A L r, P u →
      confined G A u v ∨ confined G A v u → P v)
    (p : Short G A x y d) (my : y ∈ L) (small : d ≤ r) :
    x ∈ thick G A L r ∧ (P x ↔ P y) := by
  induction p with
  | stay m => exact ⟨mem_thick.mpr ⟨m,_,my,.stay m⟩,Iff.rfl⟩
  | @step x z y d mx edge q ih =>
    obtain ⟨mz,eq⟩ := ih my (by omega)
    have mem : x ∈ thick G A L r :=
      mem_thick.mpr ⟨mx,y,my,(Short.step mx edge q).mono small⟩
    have e : confined G A x z := ⟨mx,q.start,edge⟩
    exact ⟨mem,fun px => eq.mp (closed x mem z mz px (.inl e)),
      fun py => closed z mz x mem (eq.mpr py) (.inr e)⟩

theorem thick_connected (sym : ∀ u v, G u v = G v u)
    (linked : ConnectedSet (fun u v => Short G A u v (2*r+1)) L) :
    ConnectedSet (confined G A) (thick G A L r) := by
  intro P seed closed
  obtain ⟨v,mv,pv⟩ := seed
  obtain ⟨_,u,mu,path⟩ := mem_thick.mp mv
  have onL : ∀ x ∈ L, P x := by
    refine linked P ⟨u,mu,(along closed path mu le_rfl).2.mp pv⟩ ?_
    intro x mx y my px xy
    have p : Short G A x y (r + (r+1)) := by
      rw [show r + (r+1) = 2*r+1 by omega]
      exact xy.elim id (fun q => q.flip sym)
    obtain ⟨z,left,right⟩ := p.split
    obtain ⟨mz,eq⟩ := along closed (left.flip sym) mx le_rfl
    have pz := eq.mpr px
    cases right with
    | stay _ => exact pz
    | step _ edge q =>
      obtain ⟨mw,eq'⟩ := along closed q my le_rfl
      exact eq'.mp (closed _ mz _ mw pz (.inl ⟨(mem_thick.mp mz).1,q.start,edge⟩))
  intro x hx
  obtain ⟨_,y,my,q⟩ := mem_thick.mp hx
  exact (along closed q my le_rfl).2.mpr (onL y my)

theorem thick_meet (sym : ∀ u v, G u v = G v u) {M : Area n}
    (near : ∃ u ∈ L, ∃ v ∈ M, Short G A u v (2*r)) :
    ∃ z ∈ thick G A L r, z ∈ thick G A M r := by
  obtain ⟨u,mu,v,mv,path⟩ := near
  rw [two_mul] at path
  obtain ⟨z,left,right⟩ := path.split
  exact ⟨z,mem_thick.mpr ⟨right.start,u,mu,left.flip sym⟩,
    mem_thick.mpr ⟨right.start,v,mv,right⟩⟩

/-- The gap bounds distinguish contacts of one separator vertex
from contacts of two different vertices. Include the diagonal in
`close` so that every separator vertex must have a contact. -/
structure Side (G : Fin n → Fin n → Bool) (A S : Area n) (h : ℕ) : Prop where
  large : 3 ≤ h
  away : Disjoint A S
  bags : ∃ k, ∃ T : Decomposition (confined G A) k,
    ∀ i, ∀ u ∈ T.bag i, ∀ v ∈ T.bag i, u ∈ A → v ∈ A → Short G A u v (h/2)
  linked : ∀ x ∈ S, ConnectedSet (fun u v => Short G A u v (h-2)) (contacts G A x)
  close : ∀ x ∈ S, ∀ y ∈ S, ∃ u ∈ contacts G A x, ∃ v ∈ contacts G A y,
    Short G A u v (h-3)

theorem Side.center (side : Side G A S h) (sym : ∀ u v, G u v = G v u)
    (ne : S.Nonempty) :
    ∃ a ∈ A, ∀ x ∈ S, ∃ u ∈ A, Short G A a u (h-1) ∧ G u x = true := by
  let r := h/2 - 1
  let R := fun x => thick G A (contacts G A x) r
  have large := side.large
  have gap : h-2 ≤ 2*r+1 := by dsimp [r]; omega
  have small : h-3 ≤ 2*r := by dsimp [r]; omega
  have con : ∀ x ∈ S, ConnectedSet (confined G A) (R x) := by
    intro x mx
    apply thick_connected sym
    intro P seed closed
    refine side.linked x mx P seed ?_
    intro u mu v mv pu edge
    exact closed u mu v mv pu (edge.imp (fun p => p.mono gap) (fun p => p.mono gap))
  have meet : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ R x, z ∈ R y := by
    intro x mx y my
    obtain ⟨u,mu,v,mv,p⟩ := side.close x mx y my
    exact thick_meet sym ⟨u,mu,v,mv,p.mono small⟩
  obtain ⟨_,T,diam⟩ := side.bags
  obtain ⟨i,hits⟩ := region_bag T ne con meet
  obtain ⟨x,mx⟩ := ne
  obtain ⟨a,ma,ba⟩ := hits x mx
  have inA := (mem_thick.mp ma).1
  refine ⟨a,inA,fun y my => ?_⟩
  obtain ⟨z,mz,bz⟩ := hits y my
  obtain ⟨az,u,mu,p⟩ := mem_thick.mp mz
  obtain ⟨au,edge⟩ := mem_filter.mp mu
  have dist := (diam i a ba z bz inA az).trans p
  exact ⟨u,au,dist.mono (by dsimp [r]; omega),edge⟩

end HasseJump.Frontier.Detour
