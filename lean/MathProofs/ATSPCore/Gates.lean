import MathProofs.ATSPCore.Work
import Mathlib.Data.Set.Image

/-! A straight-line Boolean network. A wire is named by its truth
function on the whole input domain X. A gate may read only two
previously available wires. The operation is fixed across all inputs. -/
namespace ATSPCore.Circuit
open Finset
open scoped Classical

abbrev Wire (X : Type) := X → Prop
abbrev Bank (X : Type) := Set (Wire X)

variable {X I : Type}

/-- A sequence of individual gates. Old wires stay available. -/
inductive Gates (G : Bank X) : ℕ → Bank X → Prop
  | start : Gates G 0 G
  | lit {k D} (g : Gates G k D) (c : Prop) : Gates G (k+1) (insert (fun _ => c) D)
  | gate {k D p q} (g : Gates G k D) (a : p ∈ D) (b : q ∈ D) (f : Prop → Prop → Prop) :
      Gates G (k+1) (insert (fun x => f (p x) (q x)) D)

def Makes (G : Bank X) (k : ℕ) (D : Bank X) :=
  ∃ t ≤ k, ∃ H, Gates G t H ∧ D ⊆ H

def Has (G : Bank X) (k : ℕ) (p : Wire X) := Makes G k {p}

variable {G D H A : Bank X} {p q : Wire X} {k l : ℕ}

lemma Gates.keeps (h : Gates G k D) : G ⊆ D := by
  induction h with
  | start => exact Set.Subset.rfl
  | lit _ _ ih | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert ..)

lemma Gates.append (h : Gates G k D) (i : A ⊆ D) (a : Gates A l H) :
    ∃ B, Gates G (k+l) B ∧ H ⊆ B := by
  induction a with
  | start => exact ⟨_,h,i⟩
  | lit _ c ih =>
    obtain ⟨_,g,s⟩ := ih
    exact ⟨_,g.lit c,Set.insert_subset_insert s⟩
  | gate _ u v f ih =>
    obtain ⟨_,g,s⟩ := ih
    exact ⟨_,g.gate (s u) (s v) f,Set.insert_subset_insert s⟩

lemma Makes.trans (h : Makes G k D) (a : Makes D l H) : Makes G (k+l) H := by
  obtain ⟨_,t,_,g,d⟩ := h
  obtain ⟨_,u,_,b,e⟩ := a
  obtain ⟨_,r,s⟩ := g.append d b
  exact ⟨_,Nat.add_le_add t u,_,r,e.trans s⟩

lemma Makes.both (h : Makes G k D) : Makes G k (G ∪ D) := by
  obtain ⟨_,t,_,g,d⟩ := h
  exact ⟨_,t,_,g,Set.union_subset g.keeps d⟩

lemma Makes.weaken (h : Makes G k D) (i : G ⊆ H) : Makes H k D := by
  have z : Makes H 0 G := ⟨0,le_rfl,_,.start,i⟩
  simpa using z.trans h

lemma Makes.pair (h : Makes G k D) (a : Makes G l H) : Makes G (k+l) (D ∪ H) := by
  have u := h.both.trans (a.weaken (H := G ∪ D) Set.subset_union_left).both
  obtain ⟨_,t,_,g,d⟩ := u
  exact ⟨_,t,_,g,fun _ z => d (z.elim (fun x => .inl (.inr x)) Or.inr)⟩

lemma Makes.mono (h : Makes G k D) (i : k ≤ l) : Makes G l D := by
  obtain ⟨_,t,b⟩ := h
  exact ⟨_,t.trans i,b⟩

lemma Makes.out (h : Makes G k D) (i : H ⊆ D) : Makes G k H := by
  obtain ⟨_,t,_,g,d⟩ := h
  exact ⟨_,t,_,g,i.trans d⟩

lemma Has.input (h : p ∈ G) : Has G 0 p :=
  ⟨0,le_rfl,_,.start,Set.singleton_subset_iff.mpr h⟩

lemma Has.lit (G : Bank X) (c : Prop) : Has G 1 (fun _ => c) :=
  ⟨1,le_rfl,_,.lit .start c,Set.singleton_subset_iff.mpr (Set.mem_insert ..)⟩

lemma Has.mono (h : Has G k p) (i : k ≤ l) : Has G l p := Makes.mono h i

lemma Has.convert (h : Has G k p) (e : ∀ x, p x ↔ q x) : Has G k q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

lemma Has.weaken (h : Has G k p) (i : G ⊆ H) : Has H k p := Makes.weaken h i

lemma Has.bin (h : Has G k p) (i : Has G l q) (f : Prop → Prop → Prop) :
    Has G (k+l+1) (fun x => f (p x) (q x)) := by
  obtain ⟨_,t,_,g,d⟩ := Makes.pair h i
  exact ⟨_,Nat.succ_le_succ t,_,g.gate (d (.inl rfl)) (d (.inr rfl)) f,
    Set.singleton_subset_iff.mpr (Set.mem_insert ..)⟩

lemma Has.neg (h : Has G k p) : Has G (k+1) (fun x => ¬ p x) := by
  obtain ⟨_,t,_,g,d⟩ := h
  exact ⟨_,Nat.succ_le_succ t,_,g.gate (d rfl) (d rfl) (fun u _ => ¬u),
    Set.singleton_subset_iff.mpr (Set.mem_insert ..)⟩

lemma Makes.thenBit (h : Makes G k D) (i : Has (G ∪ D) l p) : Has G (k+l) p :=
  h.both.trans i

lemma batch (s : Finset I) (f : I → Wire X) (h : ∀ i ∈ s, Has G k (f i)) :
    Makes G (s.card*k) (f '' (s : Set I)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,_,.start,by simp⟩
  | @insert a s na ih =>
    rw [card_insert_of_notMem na,Nat.succ_mul,coe_insert,Set.image_insert_eq,← Set.singleton_union,
      Set.union_comm]
    exact Makes.pair (ih fun i hi => h i (mem_insert_of_mem hi)) (h a (mem_insert_self ..))

lemma make [Fintype I] (f : I → Wire X) (h : ∀ i, Has G k (f i)) :
    Makes G (Fintype.card I*k) (Set.range f) := by
  simpa using batch univ f (fun i _ => h i)

lemma anyOf (s : Finset I) (p : I → Wire X) (h : ∀ i ∈ s, Has G k (p i)) :
    Has G (s.card*(k+1)+1) (fun x => ∃ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Has.lit G False
  | @insert a s na ih =>
    have g := (h a (mem_insert_self ..)).bin (ih fun i hi => h i (mem_insert_of_mem hi)) Or
    rw [card_insert_of_notMem na,Nat.succ_mul]
    exact (g.convert (q := fun x => ∃ i ∈ insert a s, p i x) (by simp)).mono (by omega)

lemma any [Fintype I] (p : I → Wire X) (h : ∀ i, Has G k (p i)) :
    Has G (Fintype.card I*(k+1)+1) (fun x => ∃ i, p i x) := by
  simpa using anyOf univ p (fun i _ => h i)

lemma every [Fintype I] (p : I → Wire X) (h : ∀ i, Has G k (p i)) :
    Has G (Fintype.card I*(k+2)+2) (fun x => ∀ i, p i x) := by
  have g := (any _ (fun i => (h i).neg)).neg
  exact g.convert (by simp)

end ATSPCore.Circuit
