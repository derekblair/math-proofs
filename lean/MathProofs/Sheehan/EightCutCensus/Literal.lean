import MathProofs.Sheehan.EightCutCensus.Paths

/-!
# Singleton support by an explicit partition of the shore edges

A spanning path and the complementary three paths need not arise by
deleting one edge of the blue cycle. The certificate gives all four walks.
Their edges must be disjoint and together exhaust the shore.
-/

namespace Sheehan.EightCutCensus

open Finset Multigraph EightCutParity EightCutShort
open scoped Classical

def triples : PerfMatch 6 := ⟨PerfMatch.canFin6A, by decide, by decide⟩

structure Partition where
  other : Fin 6 → Fin 8
  path : List Nat
  rest : List (Leg 6)

def used (n : Nat) (F : List Edge) (e : Edge) : Bool := rim n e.1 e.2 || has F e.1 e.2

def partitionTest (n : Nat) (F : List Edge) (p : Fin 8 → Nat) (a b : Fin 8)
    (w : Partition) : Bool :=
  let α : Fin 2 → Fin 8 := ![a,b]
  let β := w.other
  let A := stepEdges (p a) w.path
  let B := walkEdges (p ∘ β) w.rest
  decide (a ≠ b ∧ (∀ i j, β i = β j → i = j) ∧ ∀ i j, α i ≠ β j) &&
    simple n (A ++ B) && A.all (used n F) && B.all (used n F) &&
    walks n A (p ∘ α) perfMatch2 [(0,w.path)] && walks n B (p ∘ β) triples w.rest &&
    A.length + B.length + 4 == 2*n

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {s : Shore V E} {n : Nat} {F A B : List Edge} {v : Nat → V}

lemma Frame.order (h : Frame s.G s.S n v) : Fintype.card V = n := by
  let f (i : Fin n) := v i.val
  have hf : Function.Bijective f := by
    constructor
    · exact fun i j he => Fin.ext (h.inj i.isLt j.isLt he)
    · intro x
      obtain ⟨i,hi,hx⟩ := h.onto x
      exact ⟨⟨i,hi⟩,hx⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

private lemma partition_edges (h : Frame s.G s.S n v) (ht : Represents s.G s.S v F)
    (hf : simple n (A ++ B) = true) (ha : A.all (used n F) = true)
    (hb : B.all (used n F) = true) (hl : A.length + B.length + 4 = 2*n) :
    ∃ T, Represents s.G T v A ∧ Represents s.G Tᶜ v B := by
  have hd := h.nodup hf
  rw [List.map_append,List.nodup_append] at hd
  simp only [simple,List.all_append,Bool.and_eq_true,decide_eq_true_eq,List.nodup_append] at hf
  have hA : simple n A = true := by simp [simple,hf.1.1,hf.2.1]
  have hB : simple n B = true := by simp [simple,hf.1.2,hf.2.2.1]
  simp only [List.all_eq_true,used,Bool.or_eq_true] at ha hb
  obtain ⟨T,hT⟩ := realize h s.inj ht hA ha
  obtain ⟨U,hU⟩ := realize h s.inj ht hB hb
  have hsub : U ⊆ Tᶜ := by
    intro e he
    apply mem_compl.mpr
    intro h'
    have h1 := mem_image_of_mem s.G.ends h'
    have h2 := mem_image_of_mem s.G.ends he
    unfold Represents at hT hU
    rw [← hT,List.mem_toFinset] at h1
    rw [← hU,List.mem_toFinset] at h2
    exact hd.2.2 _ h1 _ h2 rfl
  have h1 := List.toFinset_card_of_nodup hd.1
  have h2 := List.toFinset_card_of_nodup hd.2.1
  unfold Represents at hT hU
  rw [hT,card_image_of_injective _ s.inj,List.length_map] at h1
  rw [hU,card_image_of_injective _ s.inj,List.length_map] at h2
  have hE := card_add_card_compl s.S
  have hred := cover_order s.red
  have hblue := s.blue.card_eq
  have hV := h.order
  have hT' := card_add_card_compl T
  have heq : U = Tᶜ := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨T,hT,heq ▸ hU⟩

theorem partition_sound (h : Frame s.G s.S n v) (ht : Represents s.G s.S v F)
    {p : Fin 8 → Nat} {σ : Equiv.Perm (Fin 8)} (he : ∀ i, s.p (σ i) = v (p i))
    {a b : Fin 8} {w : Partition} (hw : partitionTest n F p a b w = true) :
    HasSingletonSupport s.G s.p (σ a) (σ b) := by
  simp only [partitionTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hne,hinj,hsep⟩,hf⟩,ha⟩,hb⟩,h1⟩,h2⟩,hl⟩ := hw
  obtain ⟨T,hT,hU⟩ := partition_edges h ht hf ha hb hl
  let α : Fin 2 ↪ Fin 8 := ⟨![a,b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hne,Ne.symm hne]⟩
  let β : Fin 6 ↪ Fin 8 := ⟨w.other, fun {i j} => hinj i j⟩
  have hA : simple n (stepEdges (p a) w.path) = true := by
    simp only [simple,List.all_append,Bool.and_eq_true,decide_eq_true_eq,List.nodup_append] at hf ⊢
    exact ⟨hf.1.1,hf.2.1⟩
  have hB : simple n (walkEdges (p ∘ w.other) w.rest) = true := by
    simp only [simple,List.all_append,Bool.and_eq_true,decide_eq_true_eq,List.nodup_append] at hf ⊢
    exact ⟨hf.1.2,hf.2.2.1⟩
  refine ⟨σ.injective.ne hne,T,α.trans σ.toEmbedding,β.trans σ.toEmbedding,triples,
    rfl,rfl,fun i j => σ.injective.ne (hsep i j),?_,?_⟩
  · have hh : s.p ∘ (α.trans σ.toEmbedding) = v ∘ (p ∘ ![a,b]) := funext fun i => he (α i)
    rw [hh]
    exact h.cover s.inj hT hA h1
  · have hh : s.p ∘ (β.trans σ.toEmbedding) = v ∘ (p ∘ w.other) := funext fun i => he (β i)
    rw [hh]
    exact h.cover s.inj hU hB h2

end Sheehan.EightCutCensus
