import MathProofs.HasseJump.AnnotationRaw

/-! # A computable lift through a set of markings

The outer set contains just the distinct child records. A blank term
has one marking. The two choices of bit both produce that same record.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

abbrev Next (G : Type → Type) (K : Type) := Raw K × Finset (G (K × Bool))
abbrev Store := Next (Next (Next (Next Raw)))

structure Ops (G : Type → Type) where
  eq : ∀ (K : Type) [DecidableEq K], DecidableEq (G K)
  start : ∀ {K : Type} [DecidableEq K], Option K → G K
  mix : ∀ {K : Type} [DecidableEq K], G K → G K → G K
  change : ∀ {K L : Type} [DecidableEq K] [DecidableEq L],
    (K → L) → (Bool → K → K → Bool) → G K → G L

def ground : Ops Raw where
  eq := fun K [DecidableEq K] => inferInstance
  start := fun {K} [DecidableEq K] a => Raw.start a
  mix := fun {K} [DecidableEq K] => Raw.mix
  change := fun {K L} [DecidableEq K] [DecidableEq L] => Raw.change

variable {G F : Type → Type} {K I : Type}

def Ops.lift (o : Ops G) : Ops (Next G) where
  eq := fun K [DecidableEq K] => by
    letI := o.eq (K × Bool)
    infer_instance
  start := fun {K} [DecidableEq K] a =>
    letI := o.eq (K × Bool)
    (Raw.start a,univ.image fun b : Bool => o.start (a.map fun i => (i,b)))
  mix := fun {K} [DecidableEq K] s t =>
    letI := o.eq (K × Bool)
    (Raw.mix s.1 t.1,(s.2 ×ˢ t.2).image fun z => o.mix z.1 z.2)
  change := fun {K L} [DecidableEq K] [DecidableEq L] f r s =>
    letI := o.eq (L × Bool)
    (Raw.change f r s.1,s.2.image (o.change (fun i : K × Bool => (f i.1,i.2))
      (fun b i j => r b i.1 j.1)))

def engine : Ops Store := ground.lift.lift.lift.lift

abbrev Reader (G F : Type → Type) := {K I : Type} → (K → I) → G K → F I

def markKey (e : K → I) (x : K × Bool) : I × Prop := (e x.1,x.2 = true)

def extend (d : Reader G F) : Reader (Next G) (Layer F) :=
  fun e s => (Raw.read e s.1,d (markKey e) '' (↑s.2 : Set _))

def decode : Reader Store State := extend (extend (extend (extend Raw.read)))

def emptyGraph (I : Type) : Graph Empty I := ⟨Empty.elim,fun _ _ _ => False⟩

def oneGraph (i : I) : Graph Unit I := ⟨fun _ => i,fun _ _ _ => False⟩

/-- The map on palettes may keep earlier marks and add another. -/
structure Correct (o : Ops G) (a : Transitions F) (d : Reader G F) : Prop where
  empty : ∀ {K I : Type} [DecidableEq K] (e : K → I),
    d e (o.start none) = a.view (emptyGraph I)
  one : ∀ {K I : Type} [DecidableEq K] (e : K → I) (i : K),
    d e (o.start (some i)) = a.view (oneGraph (e i))
  mix : ∀ {K I : Type} [DecidableEq K] (e : K → I) (s t : G K),
    d e (o.mix s t) = a.merge (d e s) (d e t)
  change : ∀ {K L I J : Type} [DecidableEq K] [DecidableEq L]
    (e : K → I) (k : L → J) (f : K → L) (r : Bool → K → K → Bool)
    (g : I → J) (b : Bool → I → I → Prop),
    (∀ i, k (f i) = g (e i)) → (∀ z i j, r z i j = true ↔ b z (e i) (e j)) →
    ∀ s : G K, d k (o.change f r s) = a.update g b (d e s)

theorem ground_correct : Correct ground tests Raw.read := by
  constructor
  · intro K I _ e
    change Raw.read e (Raw.start none) = base (emptyGraph I)
    simp [Raw.read,Raw.start,Raw.hit,Raw.edges,base,emptyGraph]
  · intro K I _ e i
    change Raw.read e (Raw.start (some i)) = base (oneGraph (e i))
    simp [Raw.read,Raw.start,Raw.hit,Raw.edges,base,oneGraph]
  · intro K I _ e s t
    exact Raw.read_mix e s t
  · intro K L I J _ _ e k f r g b hf hr s
    exact Raw.read_change e k f r g b hf hr s

end HasseJump.Clique.Verifier.Sparse
