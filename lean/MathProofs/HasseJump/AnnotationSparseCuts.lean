import MathProofs.HasseJump.AnnotationSparseTests

/-! # Cuts on the finite records

A cut is a counterexample to reachability when it contains the first
point, omits the second and has no escaping arc. Reversing the selected
arcs changes only the last test.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

variable {K I : Type} {e : K → I} {p q : K → Bool} {P Q : I → Prop}

def overlap (s : Raw K) (p q : K → Bool) := occupied s (fun i => p i && q i)

theorem overlap_iff (s : Raw K) (h : Reads e p P) (k : Reads e q Q) :
    overlap s p q = true ↔ same (Raw.read e s) P Q :=
  occupied_iff s (h.both k)

def insideCut (s : Raw (K × Bool)) (p : K → Bool) := overlap s (p ∘ Prod.fst) Prod.snd

theorem insideCut_iff (s : Raw (K × Bool)) (h : Reads e p P) :
    insideCut s p = true ↔ here (Raw.read (markKey e) s) P :=
  overlap_iff s h.keep (lastBit e)

def escapeBit (s : Raw (K × Bool)) (b : Bool) : Bool :=
  let outside := fun x : K × Bool => decide (¬ x.2 = true)
  decide (incident s.arcs Prod.snd outside = true ∨
    (b = true ∧ incident s.chosen outside Prod.snd = true))

theorem escapeBit_iff (e : K → I) (s : Raw (K × Bool)) (b : Bool) :
    escapeBit s b = true ↔ across (Raw.read (markKey e) s) b := by
  unfold escapeBit
  rw [decide_eq_true_eq]
  have bit := lastBit e
  exact or_congr (edge_read s false bit bit.neg) (and_congr Iff.rfl (edge_read s true bit.neg bit))

def path (s : Next Raw K) (b : Bool) (p q : K → Bool) : Bool :=
  decide (∀ t ∈ s.2, insideCut t p = true → ¬ escapeBit t b = true → insideCut t q = true)

theorem path_iff (s : Next Raw K) (b : Bool) (h : Reads e p P) (k : Reads e q Q) :
    path s b p q = true ↔ reaches (extend Raw.read e s) b P Q := by
  rw [path,decide_eq_true_eq]
  constructor
  · rintro a _ ⟨t,ht,rfl⟩ hp closed
    exact (insideCut_iff t k).mp (a t ht ((insideCut_iff t h).mpr hp)
      (mt (escapeBit_iff e t b).mp closed))
  · intro a t ht hp closed
    exact (insideCut_iff t k).mpr (a _ ⟨t,ht,rfl⟩ ((insideCut_iff t h).mp hp)
      (mt (escapeBit_iff e t b).mpr closed))

def beforeBit (s : Next Raw K) (p q : K → Bool) : Bool :=
  decide (¬ overlap s.1 p q = true ∧ path s false p q = true)

theorem beforeBit_iff (s : Next Raw K) (h : Reads e p P) (k : Reads e q Q) :
    beforeBit s p q = true ↔ precedes (extend Raw.read e s) P Q := by
  rw [beforeBit,decide_eq_true_eq]
  exact and_congr (not_congr (overlap_iff _ h k)) (path_iff s false h k)

def cut [DecidableEq K] (s : Next (Next Raw) K) : Next Raw K :=
  (s.1,s.2.image Prod.fst)

theorem read_cut [DecidableEq K] (e : K → I) (s : Next (Next Raw) K) :
    extend Raw.read e (cut s) = oneCut (extend (extend Raw.read) e s) := by
  refine Prod.ext rfl ?_
  apply Set.ext
  intro u
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem Prod.fst ht,rfl⟩

end HasseJump.Clique.Verifier.Sparse
