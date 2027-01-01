import MathProofs.HasseJump.AnnotationSparseProof
import MathProofs.HasseJump.AnnotationRoot

/-! # Reading finite witnesses with Boolean predicates -/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

variable {K I : Type} {G F : Type → Type}

def Reads (e : K → I) (p : K → Bool) (P : I → Prop) := ∀ x, p x = true ↔ P (e x)

variable {e : K → I} {p q : K → Bool} {P Q : I → Prop}

theorem Reads.keep (h : Reads e p P) :
    Reads (markKey e) (p ∘ Prod.fst) (P ∘ Prod.fst) := fun x => h x.1

theorem lastBit (e : K → I) : Reads (markKey e) Prod.snd Prod.snd := fun _ => Iff.rfl

theorem Reads.both (h : Reads e p P) (k : Reads e q Q) :
    Reads e (fun i => p i && q i) (fun i => P i ∧ Q i) := by
  intro i
  rw [Bool.and_eq_true,h i,k i]

theorem Reads.neg (h : Reads e p P) :
    Reads e (fun i => decide (¬ p i = true)) (fun i => ¬ P i) := by
  intro i
  rw [decide_eq_true_eq,h i]

def occupied (s : Raw K) (p : K → Bool) : Bool :=
  decide (∃ x ∈ s.used, p x = true)

def incident (a : Finset (K × K)) (p q : K → Bool) : Bool :=
  decide (∃ x ∈ a, p x.1 = true ∧ q x.2 = true)

theorem occupied_iff (s : Raw K) (h : Reads e p P) :
    occupied s p = true ↔ (Raw.read e s).1 P := by
  unfold Reads at h
  simp only [occupied,decide_eq_true_eq,h,Raw.read]

theorem incident_iff (a : Finset (K × K)) (h : Reads e p P) (k : Reads e q Q) :
    incident a p q = true ↔ Raw.hit a (P ∘ e) (Q ∘ e) := by
  unfold Reads at h k
  simp only [incident,decide_eq_true_eq,h,k,Raw.hit,Function.comp_apply]

theorem edge_read (s : Raw K) (b : Bool) (h : Reads e p P) (k : Reads e q Q) :
    incident (s.edges b) p q = true ↔ (Raw.read e s).2.2 b P Q :=
  incident_iff _ h k

def singletonBit (s : Raw (K × Bool)) : Bool :=
  decide (occupied s Prod.snd = true ∧ ¬ incident s.apart Prod.snd Prod.snd = true)

theorem singletonBit_iff (e : K → I) (s : Raw (K × Bool)) :
    singletonBit s = true ↔ single (Raw.read (markKey e) s) := by
  rw [singletonBit,decide_eq_true_eq]
  exact and_congr (occupied_iff s (lastBit e))
    (not_congr (incident_iff _ (lastBit e) (lastBit e)))

def points (s : Next (Next G) K) (f : Next G (K × Bool) → Bool) : Bool :=
  decide (∀ t ∈ s.2, singletonBit t.1 = true → f t = true)

theorem points_iff (d : Reader G F) (e : K → I) (s : Next (Next G) K)
    (f : Next G (K × Bool) → Bool) (g : Layer F (I × Prop) → Prop)
    (ok : ∀ t, f t = true ↔ g (extend d (markKey e) t)) :
    points s f = true ↔ allPoints (extend (extend d) e s) g := by
  rw [points,decide_eq_true_eq]
  constructor
  · rintro h _ ⟨t,ht,rfl⟩ one
    exact (ok t).mp (h t ht ((singletonBit_iff e t.1).mpr one))
  · intro h t ht one
    exact (ok t).mpr (h _ ⟨t,ht,rfl⟩ ((singletonBit_iff e t.1).mp one))

end HasseJump.Clique.Verifier.Sparse
