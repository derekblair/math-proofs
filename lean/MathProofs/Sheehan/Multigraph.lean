import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Sym2

/-!
# Finite loopless multigraphs, spanning trees, and fundamental cycles

This module defines finite loopless labeled multigraphs (`Sheehan.Multigraph`) together with
edge-subset degrees, the handshaking lemma, connected-component counting, spanning trees,
fundamental cycles of unicyclic subgraphs, Hamilton cycles, unordered Hamilton decompositions,
and a bridge from Mathlib's `SimpleGraph`.

The entire API is kept purely on `Finset E` with zero `sorry`, zero `native_decide`, and zero
non-standard axioms.
-/

namespace Sheehan

open Finset

/-- A loopless labeled multigraph with vertex type `V` and edge type `E`. -/
structure Multigraph (V E : Type*) where
  ends : E → Sym2 V
  loopless : ∀ e, ¬ (ends e).IsDiag

namespace Multigraph

variable {V E : Type*}

/-- The other endpoint of a loopless edge `e` incident to `v`. -/
noncomputable def other (G : Multigraph V E) (e : E) (v : V) (hv : v ∈ G.ends e) : V :=
  Sym2.Mem.other hv

lemma ends_eq_mk_other (G : Multigraph V E) (e : E) (v : V) (hv : v ∈ G.ends e) :
    G.ends e = s(v, G.other e v hv) :=
  (Sym2.other_spec hv).symm

lemma other_mem (G : Multigraph V E) (e : E) (v : V) (hv : v ∈ G.ends e) :
    G.other e v hv ∈ G.ends e := by
  rw [G.ends_eq_mk_other e v hv]
  exact Sym2.mem_mk_right v _

lemma other_ne (G : Multigraph V E) (e : E) (v : V) (hv : v ∈ G.ends e) :
    G.other e v hv ≠ v := by
  intro h
  have hdiag : (G.ends e).IsDiag := by
    rw [G.ends_eq_mk_other e v hv, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  exact G.loopless e hdiag

lemma other_eq_of_ends_eq (G : Multigraph V E) {e : E} {u v : V}
    (he : G.ends e = s(u, v)) (hu : u ∈ G.ends e) :
    G.other e u hu = v := by
  have h := G.ends_eq_mk_other e u hu
  rw [he] at h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2.symm
  · exact h1.symm.trans h2.symm

lemma other_other (G : Multigraph V E) (e : E) (v : V) (hv : v ∈ G.ends e) :
    G.other e (G.other e v hv) (G.other_mem e v hv) = v := by
  apply G.other_eq_of_ends_eq
  rw [Sym2.eq_swap]
  exact G.ends_eq_mk_other e v hv

lemma mem_ends_iff_other (G : Multigraph V E) {e : E} {u v : V} (hu : u ∈ G.ends e) :
    G.ends e = s(u, v) ↔ G.other e u hu = v := by
  constructor
  · intro he
    exact G.other_eq_of_ends_eq he hu
  · intro hv
    rw [← hv]
    exact G.ends_eq_mk_other e u hu

lemma exists_ends_pair (G : Multigraph V E) (e : E) :
    ∃ u v : V, u ≠ v ∧ G.ends e = s(u, v) := by
  have h : ∀ z : Sym2 V, ¬ z.IsDiag → ∃ u v : V, u ≠ v ∧ z = s(u, v) := by
    intro z
    induction z using Sym2.ind with
    | _ u v =>
      intro hnd
      refine ⟨u, v, ?_, rfl⟩
      intro huv
      subst huv
      exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
  exact h (G.ends e) (G.loopless e)

/-! ### Incidence and degree -/

section Degrees

variable [DecidableEq V]

/-- Edges of `S` incident to vertex `v`. -/
def incEdges (G : Multigraph V E) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => v ∈ G.ends e)

/-- Degree of vertex `v` in edge subset `S`. -/
def deg (G : Multigraph V E) (S : Finset E) (v : V) : ℕ :=
  (G.incEdges S v).card

@[simp]
lemma mem_incEdges {G : Multigraph V E} {S : Finset E} {v : V} {e : E} :
    e ∈ G.incEdges S v ↔ e ∈ S ∧ v ∈ G.ends e := by
  simp [incEdges]

@[simp]
lemma deg_empty (G : Multigraph V E) (v : V) : G.deg ∅ v = 0 := by
  simp [deg, incEdges]

lemma incEdges_insert [DecidableEq E] (G : Multigraph V E) (S : Finset E) (e : E) (v : V) :
    G.incEdges (insert e S) v =
      if v ∈ G.ends e then insert e (G.incEdges S v) else G.incEdges S v := by
  simp only [incEdges, filter_insert]

lemma deg_insert_of_notMem [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    (he : e ∉ S) (v : V) :
    G.deg (insert e S) v = G.deg S v + if v ∈ G.ends e then 1 else 0 := by
  unfold deg
  rw [incEdges_insert]
  split_ifs with hv
  · rw [card_insert_of_notMem]
    simp [he]
  · simp

lemma deg_erase_of_mem [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    (he : e ∈ S) (v : V) :
    G.deg (S.erase e) v + (if v ∈ G.ends e then 1 else 0) = G.deg S v := by
  have h := G.deg_insert_of_notMem (S := S.erase e) (e := e) (notMem_erase e S) v
  rw [insert_erase he] at h
  exact h.symm

lemma deg_erase_mem_eq [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    (he : e ∈ S) {v : V} (hv : v ∈ G.ends e) :
    G.deg (S.erase e) v + 1 = G.deg S v := by
  simpa [hv] using G.deg_erase_of_mem he v

lemma deg_erase_notMem_eq [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    (he : e ∈ S) {v : V} (hv : v ∉ G.ends e) :
    G.deg (S.erase e) v = G.deg S v := by
  simpa [hv] using G.deg_erase_of_mem he v

lemma deg_union_of_disjoint [DecidableEq E] (G : Multigraph V E) {S T : Finset E}
    (h : Disjoint S T) (v : V) :
    G.deg (S ∪ T) v = G.deg S v + G.deg T v := by
  unfold deg incEdges
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma deg_mono (G : Multigraph V E) {S T : Finset E} (h : S ⊆ T) (v : V) :
    G.deg S v ≤ G.deg T v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_pos_iff (G : Multigraph V E) {S : Finset E} {v : V} :
    0 < G.deg S v ↔ ∃ e ∈ S, v ∈ G.ends e := by
  simp [deg, incEdges, card_pos, Finset.Nonempty]

lemma deg_eq_zero_iff (G : Multigraph V E) {S : Finset E} {v : V} :
    G.deg S v = 0 ↔ ∀ e ∈ S, v ∉ G.ends e := by
  simp [deg, incEdges, filter_eq_empty_iff]

lemma card_endpoints_eq_two [Fintype V] (G : Multigraph V E) (e : E) :
    (univ.filter fun v : V => v ∈ G.ends e).card = 2 := by
  rcases G.exists_ends_pair e with ⟨u, v, huv, he⟩
  have hset : (univ.filter fun x : V => x ∈ G.ends e) = {u, v} := by
    ext x
    simp [he, Sym2.mem_iff]
  rw [hset, card_pair huv]

/-- Handshaking lemma for any edge subset `S` of a finite loopless multigraph. -/
theorem sum_deg_eq_two_mul_card [Fintype V] (G : Multigraph V E) (S : Finset E) :
    ∑ v : V, G.deg S v = 2 * S.card := by
  have h1 : ∑ v : V, G.deg S v = ∑ v : V, ∑ e ∈ S, if v ∈ G.ends e then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    simp [deg, incEdges, card_filter]
  rw [h1, sum_comm]
  have h2 : ∀ e ∈ S, (∑ v : V, if v ∈ G.ends e then 1 else 0) = 2 := fun e _ => by
    rw [← card_filter]
    exact G.card_endpoints_eq_two e
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- Cut-degree identity: the sum of degrees over a vertex subset `A` equals twice the number
of internal edges plus the number of cut edges crossing `A`. -/
theorem sum_deg_subset [Fintype V] (G : Multigraph V E) (S : Finset E) (A : Finset V) :
    ∑ v ∈ A, G.deg S v =
      2 * (S.filter fun e => ∀ x ∈ G.ends e, x ∈ A).card +
      (S.filter fun e => (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1).card := by
  classical
  have h1 : ∑ v ∈ A, G.deg S v = ∑ e ∈ S, (A.filter fun v => v ∈ G.ends e).card := by
    have h0 : ∑ v ∈ A, G.deg S v = ∑ v ∈ A, ∑ e ∈ S, if v ∈ G.ends e then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      simp [deg, incEdges, card_filter]
    rw [h0, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [card_filter]
  rw [h1]
  have heq : ∀ e : E,
      (A.filter fun v => v ∈ G.ends e).card =
        (if ∀ x ∈ G.ends e, x ∈ A then 2 else 0) +
        (if (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1 then 1 else 0) := by
    intro e
    rcases G.exists_ends_pair e with ⟨u, v, huv, he⟩
    have hf : (A.filter fun x => x ∈ G.ends e) = (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e) := by
      ext x; simp
    rw [← hf]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · have hs : (A.filter fun x => x ∈ G.ends e) = {u, v} := by
        ext x; simp only [mem_filter, he, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl) <;> exact ⟨‹_›, by simp⟩
      have hall : ∀ x ∈ G.ends e, x ∈ A := by
        intro x hx; rw [he, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
      rw [hs, card_pair huv]
      split_ifs <;> omega
    · have hs : (A.filter fun x => x ∈ G.ends e) = {u} := by
        ext x; simp only [mem_filter, he, Sym2.mem_iff, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd hx hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      have hall : ¬ ∀ x ∈ G.ends e, x ∈ A := fun h => hv (h v (by simp [he]))
      rw [hs, card_singleton]
      split_ifs <;> omega
    · have hs : (A.filter fun x => x ∈ G.ends e) = {v} := by
        ext x; simp only [mem_filter, he, Sym2.mem_iff, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact absurd hx hu
          · rfl
        · rintro rfl; exact ⟨hv, Or.inr rfl⟩
      have hall : ¬ ∀ x ∈ G.ends e, x ∈ A := fun h => hu (h u (by simp [he]))
      rw [hs, card_singleton]
      split_ifs <;> omega
    · have hs : (A.filter fun x => x ∈ G.ends e) = ∅ := by
        ext x; simp only [mem_filter, he, Sym2.mem_iff, notMem_empty, iff_false]
        rintro ⟨hx, rfl | rfl⟩ <;> contradiction
      have hall : ¬ ∀ x ∈ G.ends e, x ∈ A := fun h => hu (h u (by simp [he]))
      rw [hs, card_empty]
      split_ifs <;> omega
  calc
    ∑ e ∈ S, (A.filter fun v => v ∈ G.ends e).card
      = ∑ e ∈ S, ((if ∀ x ∈ G.ends e, x ∈ A then 2 else 0) +
          (if (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1 then 1 else 0)) :=
        sum_congr rfl fun e _ => heq e
    _ = (∑ e ∈ S, if ∀ x ∈ G.ends e, x ∈ A then 2 else 0) +
        (∑ e ∈ S, if (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1 then 1 else 0) :=
        sum_add_distrib
    _ = 2 * (S.filter fun e => ∀ x ∈ G.ends e, x ∈ A).card +
        (S.filter fun e => (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1).card := by
        congr 1
        · rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
        · rw [← card_filter]

/-- For a vertex subset `A` with no crossing edges in `S`, the sum of degrees in `A` is even. -/
theorem even_sum_deg_of_closed [Fintype V] (G : Multigraph V E) (S : Finset E) (A : Finset V)
    (hclosed : ∀ e ∈ S, ∀ u ∈ A, ∀ v, G.ends e = s(u, v) → v ∈ A) :
    Even (∑ v ∈ A, G.deg S v) := by
  classical
  have hcut : (S.filter fun e => (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e he hcard
    rcases G.exists_ends_pair e with ⟨u, v, huv, hends⟩
    by_cases hu : u ∈ A
    · have hv : v ∈ A := hclosed e he u hu v hends
      have hs : (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e) = {u, v} := by
        ext x; simp only [mem_filter, mem_univ, true_and, hends, Sym2.mem_iff, mem_insert,
          mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl) <;> exact ⟨‹_›, by simp⟩
      rw [hs, card_pair huv] at hcard; omega
    · by_cases hv : v ∈ A
      · exact hu (hclosed e he v hv u (by rw [hends, Sym2.eq_swap]))
      · have hs : (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e) = ∅ := by
          ext x; simp only [mem_filter, mem_univ, true_and, hends, Sym2.mem_iff, notMem_empty,
            iff_false]
          rintro ⟨hx, rfl | rfl⟩ <;> contradiction
        rw [hs, card_empty] at hcard; omega
  rw [G.sum_deg_subset S A, hcut, card_empty, add_zero]
  exact even_two_mul _

end Degrees

/-! ### Simple graph projection and connectivity -/

/-- Simple graph on `V` induced by edge subset `S` (ignoring edge multiplicities). -/
def toSimpleGraph (G : Multigraph V E) (S : Finset E) : SimpleGraph V where
  Adj u v := ∃ e ∈ S, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, hend⟩ => ⟨e, he, hend.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨e, _, hend⟩ => G.loopless e (hend ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

lemma adj_toSimpleGraph_iff (G : Multigraph V E) (S : Finset E) (u v : V) :
    (G.toSimpleGraph S).Adj u v ↔ ∃ e ∈ S, G.ends e = s(u, v) := Iff.rfl

lemma toSimpleGraph_mono (G : Multigraph V E) {S T : Finset E} (h : S ⊆ T) :
    G.toSimpleGraph S ≤ G.toSimpleGraph T := by
  intro u v ⟨e, he, hend⟩
  exact ⟨e, h he, hend⟩

lemma reachable_mono (G : Multigraph V E) {S T : Finset E} (h : S ⊆ T) {u v : V}
    (hr : (G.toSimpleGraph S).Reachable u v) : (G.toSimpleGraph T).Reachable u v :=
  hr.mono (G.toSimpleGraph_mono h)

lemma connected_mono (G : Multigraph V E) {S T : Finset E} (h : S ⊆ T)
    (hc : (G.toSimpleGraph S).Connected) : (G.toSimpleGraph T).Connected :=
  hc.mono (G.toSimpleGraph_mono h)

lemma reachable_insert_iff_of_reachable [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    {a b : V} (he : G.ends e = s(a, b)) (hab : (G.toSimpleGraph S).Reachable a b) (x y : V) :
    (G.toSimpleGraph (insert e S)).Reachable x y ↔ (G.toSimpleGraph S).Reachable x y := by
  constructor
  · intro h
    rcases h with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v z huv _ ih =>
      have hstep : (G.toSimpleGraph S).Reachable u v := by
        rcases huv with ⟨e', he', hend'⟩
        rcases mem_insert.mp he' with rfl | heS
        · rw [he] at hend'
          rcases Sym2.eq_iff.mp hend' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        · exact SimpleGraph.Adj.reachable ⟨e', heS, hend'⟩
      exact hstep.trans ih
  · exact G.reachable_mono (subset_insert e S)

/-- Reachability after inserting a single edge `e = s(a, b)` into `S`. -/
lemma reachable_insert_iff [DecidableEq E] (G : Multigraph V E) {S : Finset E} {e : E}
    {a b : V} (he : G.ends e = s(a, b)) (x y : V) :
    (G.toSimpleGraph (insert e S)).Reachable x y ↔
      (G.toSimpleGraph S).Reachable x y ∨
      ((G.toSimpleGraph S).Reachable x a ∧ (G.toSimpleGraph S).Reachable b y) ∨
      ((G.toSimpleGraph S).Reachable x b ∧ (G.toSimpleGraph S).Reachable a y) := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u v z huv _ ih =>
      have hstep : (G.toSimpleGraph S).Reachable u v ∨
          ((G.toSimpleGraph S).Reachable u a ∧ (G.toSimpleGraph S).Reachable b v) ∨
          ((G.toSimpleGraph S).Reachable u b ∧ (G.toSimpleGraph S).Reachable a v) := by
        rcases huv with ⟨e', he', hend'⟩
        rcases mem_insert.mp he' with rfl | heS
        · rw [he] at hend'
          rcases Sym2.eq_iff.mp hend' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
          · exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
        · exact Or.inl (SimpleGraph.Adj.reachable ⟨e', heS, hend'⟩)
      rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ih with r1 | ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact Or.inl (h1.trans r1)
      · exact Or.inr (Or.inl ⟨h1.trans r1, r2⟩)
      · exact Or.inr (Or.inr ⟨h1.trans r1, r2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.trans r1⟩)
      · exact Or.inr (Or.inl ⟨h1, r2⟩)
      · exact Or.inl (h1.trans r2)
      · exact Or.inr (Or.inr ⟨h1, h2.trans r1⟩)
      · exact Or.inl (h1.trans r2)
      · exact Or.inr (Or.inr ⟨h1, r2⟩)
  · intro h
    have hab : (G.toSimpleGraph (insert e S)).Reachable a b :=
      SimpleGraph.Adj.reachable ⟨e, mem_insert_self e S, he⟩
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.reachable_mono (subset_insert e S) h1
    · exact (G.reachable_mono (subset_insert e S) h1).trans
        (hab.trans (G.reachable_mono (subset_insert e S) h2))
    · exact (G.reachable_mono (subset_insert e S) h1).trans
        (hab.symm.trans (G.reachable_mono (subset_insert e S) h2))

/-- Number of connected components of `G.toSimpleGraph S`. -/
noncomputable def numComp [Fintype V] (G : Multigraph V E) (S : Finset E) : ℕ :=
  Nat.card (G.toSimpleGraph S).ConnectedComponent

lemma finite_connectedComponent [Finite V] (G : Multigraph V E) (S : Finset E) :
    Finite (G.toSimpleGraph S).ConnectedComponent :=
  Finite.of_surjective (G.toSimpleGraph S).connectedComponentMk (fun c => c.exists_rep)

lemma numComp_empty [Fintype V] (G : Multigraph V E) :
    G.numComp ∅ = Fintype.card V := by
  unfold numComp
  have hbot : G.toSimpleGraph ∅ = ⊥ := by
    ext u v; simp [toSimpleGraph]
  rw [hbot, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (SimpleGraph.connectedComponentMk (⊥ : SimpleGraph V))
    ⟨fun u v h => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h),
     fun c => c.exists_rep⟩)

lemma numComp_eq_one_iff_connected [Fintype V] [Nonempty V] (G : Multigraph V E) (S : Finset E) :
    G.numComp S = 1 ↔ (G.toSimpleGraph S).Connected := by
  have : Finite (G.toSimpleGraph S).ConnectedComponent := G.finite_connectedComponent S
  let : Fintype (G.toSimpleGraph S).ConnectedComponent := Fintype.ofFinite _
  unfold numComp
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u v => ?_⟩
    exact SimpleGraph.ConnectedComponent.exact ((hc _).trans (hc _).symm)
  · intro hconn
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨(G.toSimpleGraph S).connectedComponentMk v₀, fun c => ?_⟩
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn v v₀)

lemma numComp_insert_of_reachable [Fintype V] [DecidableEq E] (G : Multigraph V E)
    {S : Finset E} {e : E} {a b : V} (he : G.ends e = s(a, b))
    (hab : (G.toSimpleGraph S).Reachable a b) :
    G.numComp (insert e S) = G.numComp S := by
  unfold numComp
  refine Nat.card_congr ?_
  let f : (G.toSimpleGraph (insert e S)).ConnectedComponent → (G.toSimpleGraph S).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v => (G.toSimpleGraph S).connectedComponentMk v)
      (fun u v p _ => SimpleGraph.ConnectedComponent.sound
        ((G.reachable_insert_iff_of_reachable he hab u v).mp ⟨p⟩))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro c₁ c₂ h
    obtain ⟨u, rfl⟩ := c₁.exists_rep
    obtain ⟨v, rfl⟩ := c₂.exists_rep
    exact SimpleGraph.ConnectedComponent.sound
      ((G.reachable_insert_iff_of_reachable he hab u v).mpr
        (SimpleGraph.ConnectedComponent.exact h))
  · intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨(G.toSimpleGraph (insert e S)).connectedComponentMk v, rfl⟩

lemma numComp_insert_of_not_reachable [Fintype V] [DecidableEq E] (G : Multigraph V E)
    {S : Finset E} {e : E} {a b : V} (he : G.ends e = s(a, b))
    (hab : ¬ (G.toSimpleGraph S).Reachable a b) :
    G.numComp (insert e S) + 1 = G.numComp S := by
  classical
  have : Finite (G.toSimpleGraph S).ConnectedComponent := G.finite_connectedComponent S
  have : Finite (G.toSimpleGraph (insert e S)).ConnectedComponent :=
    G.finite_connectedComponent (insert e S)
  let : Fintype (G.toSimpleGraph S).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (G.toSimpleGraph (insert e S)).ConnectedComponent := Fintype.ofFinite _
  unfold numComp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let ca := (G.toSimpleGraph S).connectedComponentMk a
  let cb := (G.toSimpleGraph S).connectedComponentMk b
  have hne : ca ≠ cb := fun h => hab (SimpleGraph.ConnectedComponent.exact h)
  let f : (G.toSimpleGraph S).ConnectedComponent →
      (G.toSimpleGraph (insert e S)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (G.toSimpleGraph_mono (subset_insert e S)))
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨(G.toSimpleGraph S).connectedComponentMk v, SimpleGraph.ConnectedComponent.map_mk _ v⟩
  have hfab : f ca = f cb := by
    change SimpleGraph.ConnectedComponent.map _ ((G.toSimpleGraph S).connectedComponentMk a) =
      SimpleGraph.ConnectedComponent.map _ ((G.toSimpleGraph S).connectedComponentMk b)
    rw [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.map_mk]
    exact SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ⟨e, mem_insert_self e S, he⟩)
  have hfiber : ∀ c₁ c₂, f c₁ = f c₂ ↔ c₁ = c₂ ∨ (c₁ = ca ∧ c₂ = cb) ∨ (c₁ = cb ∧ c₂ = ca) := by
    intro c₁ c₂
    obtain ⟨x, rfl⟩ := c₁.exists_rep
    obtain ⟨y, rfl⟩ := c₂.exists_rep
    constructor
    · intro h
      have h' : (G.toSimpleGraph (insert e S)).connectedComponentMk x =
          (G.toSimpleGraph (insert e S)).connectedComponentMk y := h
      have hr := (G.reachable_insert_iff he x y).mp (SimpleGraph.ConnectedComponent.exact h')
      rcases hr with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (SimpleGraph.ConnectedComponent.sound h1)
      · exact Or.inr (Or.inl ⟨SimpleGraph.ConnectedComponent.sound h1,
          SimpleGraph.ConnectedComponent.sound h2.symm⟩)
      · exact Or.inr (Or.inr ⟨SimpleGraph.ConnectedComponent.sound h1,
          SimpleGraph.ConnectedComponent.sound h2.symm⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h]
      · rw [h1, h2, hfab]
      · rw [h1, h2, hfab]
  have hcard_erase : (univ.erase cb).card + 1 = Fintype.card (G.toSimpleGraph S).ConnectedComponent := by
    rw [card_erase_of_mem (mem_univ cb), card_univ]
    have hpos : 0 < Fintype.card (G.toSimpleGraph S).ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cb⟩
    omega
  rw [← hcard_erase]
  congr 1
  symm
  refine Finset.card_bij (fun c _ => f c) (fun _ _ => mem_univ _) ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h
    have hne1 : c₁ ≠ cb := (mem_erase.mp hc₁).1
    have hne2 : c₂ ≠ cb := (mem_erase.mp hc₂).1
    rcases (hfiber c₁ c₂).mp h with rfl | ⟨_, h2⟩ | ⟨h1, _⟩
    · rfl
    · exact absurd h2 hne2
    · exact absurd h1 hne1
  · intro y _
    obtain ⟨c, rfl⟩ := hsurj y
    by_cases hcb : c = cb
    · refine ⟨ca, mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
      rw [hcb, hfab]
    · exact ⟨c, mem_erase.mpr ⟨hcb, mem_univ _⟩, rfl⟩

lemma numComp_insert_ge [Fintype V] [DecidableEq E] (G : Multigraph V E) (S : Finset E) (e : E) :
    G.numComp S ≤ G.numComp (insert e S) + 1 := by
  rcases G.exists_ends_pair e with ⟨a, b, _, he⟩
  by_cases hab : (G.toSimpleGraph S).Reachable a b
  · rw [G.numComp_insert_of_reachable he hab]; omega
  · rw [G.numComp_insert_of_not_reachable he hab]

/-- Fundamental lower bound: `|V| ≤ |S| + numComp S`. -/
theorem card_vert_le_card_add_numComp [Fintype V] [DecidableEq E] (G : Multigraph V E)
    (S : Finset E) :
    Fintype.card V ≤ S.card + G.numComp S := by
  induction S using Finset.induction_on with
  | empty => simp [G.numComp_empty]
  | @insert e S he ih =>
    rw [card_insert_of_notMem he]
    have h := G.numComp_insert_ge S e
    omega

/-- Every connected edge subset on a nonempty vertex set has at least `|V| - 1` edges. -/
theorem card_vert_le_card_add_one_of_connected [Fintype V] [DecidableEq E] (G : Multigraph V E)
    {S : Finset E} (hc : (G.toSimpleGraph S).Connected) :
    Fintype.card V ≤ S.card + 1 := by
  have : Nonempty V := hc.nonempty
  have h := G.card_vert_le_card_add_numComp S
  rw [(G.numComp_eq_one_iff_connected S).mpr hc] at h
  exact h

/-! ### Spanning trees and fundamental cycles -/

section SpanningTree

variable [Fintype V] [DecidableEq E]

/-- A spanning tree of a loopless multigraph: connected with `|V| - 1` edges. -/
def IsSpanningTree (G : Multigraph V E) (S : Finset E) : Prop :=
  (G.toSimpleGraph S).Connected ∧ S.card + 1 = Fintype.card V

lemma IsSpanningTree.not_reachable_erase {G : Multigraph V E} {S : Finset E}
    (hT : G.IsSpanningTree S) {e : E} (he : e ∈ S) {a b : V} (hend : G.ends e = s(a, b)) :
    ¬ (G.toSimpleGraph (S.erase e)).Reachable a b := by
  intro hab
  have : Nonempty V := hT.1.nonempty
  have h1 := G.numComp_insert_of_reachable (S := S.erase e) hend hab
  rw [insert_erase he, (G.numComp_eq_one_iff_connected S).mpr hT.1] at h1
  have hc : (G.toSimpleGraph (S.erase e)).Connected :=
    (G.numComp_eq_one_iff_connected (S.erase e)).mp h1.symm
  have hle := G.card_vert_le_card_add_one_of_connected hc
  have hcard : (S.erase e).card + 1 = S.card := card_erase_add_one he
  have hT2 := hT.2
  omega

lemma IsSpanningTree.ends_injOn {G : Multigraph V E} {S : Finset E}
    (hT : G.IsSpanningTree S) : Set.InjOn G.ends (S : Set E) := by
  intro e₁ he₁ e₂ he₂ hend
  by_contra hne
  rcases G.exists_ends_pair e₁ with ⟨a, b, _, h1⟩
  have h2 : G.ends e₂ = s(a, b) := hend.symm.trans h1
  have hr : (G.toSimpleGraph (S.erase e₁)).Reachable a b :=
    SimpleGraph.Adj.reachable ⟨e₂, mem_erase.mpr ⟨Ne.symm hne, he₂⟩, h2⟩
  exact hT.not_reachable_erase he₁ h1 hr

lemma IsSpanningTree.numComp_erase {G : Multigraph V E} {S : Finset E}
    (hT : G.IsSpanningTree S) {e : E} (he : e ∈ S) :
    G.numComp (S.erase e) = 2 := by
  have : Nonempty V := hT.1.nonempty
  rcases G.exists_ends_pair e with ⟨a, b, _, hend⟩
  have hnr := hT.not_reachable_erase he hend
  have h := G.numComp_insert_of_not_reachable (S := S.erase e) hend hnr
  rw [insert_erase he, (G.numComp_eq_one_iff_connected S).mpr hT.1] at h
  omega

/-- Deleting an edge `e = {a, b}` of a spanning tree leaves every vertex reachable from `a` or `b`. -/
lemma IsSpanningTree.reachable_erase_or {G : Multigraph V E} {S : Finset E}
    (hT : G.IsSpanningTree S) {e : E} (he : e ∈ S) {a b : V} (hend : G.ends e = s(a, b))
    (x : V) :
    (G.toSimpleGraph (S.erase e)).Reachable x a ∨ (G.toSimpleGraph (S.erase e)).Reachable x b := by
  have hx : (G.toSimpleGraph (insert e (S.erase e))).Reachable x a := by
    rw [insert_erase he]; exact hT.1 x a
  rcases (G.reachable_insert_iff hend x a).mp hx with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- Swapping `e ∈ S` out and `f ∉ S` in preserves being a spanning tree iff `e` separates
the endpoints of `f` in `S`. -/
lemma IsSpanningTree.swap_iff {G : Multigraph V E} {S : Finset E} (hT : G.IsSpanningTree S)
    {e f : E} (he : e ∈ S) (hf : f ∉ S) {a b : V} (hfend : G.ends f = s(a, b)) :
    G.IsSpanningTree (insert f (S.erase e)) ↔ ¬ (G.toSimpleGraph (S.erase e)).Reachable a b := by
  have : Nonempty V := hT.1.nonempty
  have hf' : f ∉ S.erase e := fun h => hf (mem_of_mem_erase h)
  have hcard : (insert f (S.erase e)).card + 1 = Fintype.card V := by
    rw [card_insert_of_notMem hf', card_erase_add_one he, hT.2]
  constructor
  · intro hT' hab
    have h := G.numComp_insert_of_reachable (S := S.erase e) hfend hab
    rw [(G.numComp_eq_one_iff_connected _).mpr hT'.1, hT.numComp_erase he] at h
    omega
  · intro hnr
    refine ⟨?_, hcard⟩
    have h := G.numComp_insert_of_not_reachable (S := S.erase e) hfend hnr
    rw [hT.numComp_erase he] at h
    exact (G.numComp_eq_one_iff_connected _).mp (by omega)

/-- The fundamental cycle of an edge `f ∉ S` with respect to a spanning tree `S`:
`f` together with all edges of `S` that separate the endpoints of `f`. -/
noncomputable def fundCycle (G : Multigraph V E) (S : Finset E) (f : E) : Finset E := by
  classical
  exact (insert f S).filter fun g => G.IsSpanningTree ((insert f S).erase g)

lemma mem_fundCycle_self (G : Multigraph V E) {S : Finset E} (hT : G.IsSpanningTree S)
    {f : E} (hf : f ∉ S) :
    f ∈ G.fundCycle S f := by
  classical
  unfold fundCycle
  simp [erase_insert hf, hT]

lemma mem_fundCycle_iff_of_mem (G : Multigraph V E) {S : Finset E} (hT : G.IsSpanningTree S)
    {f : E} (hf : f ∉ S) {a b : V} (hfend : G.ends f = s(a, b)) {e : E} (he : e ∈ S) :
    e ∈ G.fundCycle S f ↔ ¬ (G.toSimpleGraph (S.erase e)).Reachable a b := by
  classical
  unfold fundCycle
  have hne : e ≠ f := fun h => hf (h ▸ he)
  have herase : (insert f S).erase e = insert f (S.erase e) := by
    ext g
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨hg1, rfl | hg2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hg1, hg2⟩
    · rintro (rfl | ⟨hg1, hg2⟩)
      · exact ⟨Ne.symm hne, Or.inl rfl⟩
      · exact ⟨hg1, Or.inr hg2⟩
  simp only [mem_filter, mem_insert, he, or_true, true_and, herase]
  exact hT.swap_iff he hf hfend

lemma fundCycle_subset (G : Multigraph V E) (S : Finset E) (f : E) :
    G.fundCycle S f ⊆ insert f S := by
  classical
  exact filter_subset _ _

/-- Swapping any edge `e ≠ f` of `fundCycle S f` with `f` preserves the fundamental cycle. -/
lemma fundCycle_swap_eq (G : Multigraph V E) {S : Finset E} {f e : E}
    (heS : e ∈ S) :
    G.fundCycle (insert f (S.erase e)) e = G.fundCycle S f := by
  classical
  unfold fundCycle
  have hset : insert e (insert f (S.erase e)) = insert f S := by
    rw [insert_comm, insert_erase heS]
  rw [hset]

/-- Every simple path `p` in a spanning tree `S` lifts to a unique edge subset `P ⊆ S` with
exact path degrees. -/
lemma IsSpanningTree.walk_edges_deg [DecidableEq V] {G : Multigraph V E} {S : Finset E}
    (hT : G.IsSpanningTree S) {a b : V} (p : (G.toSimpleGraph S).Walk a b) (hp : p.IsPath) :
    ∃ P : Finset E, P ⊆ S ∧
      (∀ e ∈ S, e ∈ P ↔ G.ends e ∈ p.edges) ∧
      (∀ v : V, G.deg P v =
        if a = b then 0
        else if v = a ∨ v = b then 1
        else if v ∈ p.support then 2 else 0) := by
  classical
  induction p with
  | nil =>
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · intro e _; simp
    · intro v; simp
  | @cons u v w huv q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have hu_not : u ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff huv q).mp hp).2
    have huv_ne : u ≠ v := huv.ne
    have huw_ne : u ≠ w := fun h => hu_not (h ▸ q.end_mem_support)
    obtain ⟨e₀, he₀S, he₀end⟩ := (G.adj_toSimpleGraph_iff S u v).mp huv
    obtain ⟨Q, hQS, hQmem, hQdeg⟩ := ih hq_path
    have he₀_notQ : e₀ ∉ Q := by
      intro hmem
      have hedge : s(u, v) ∈ q.edges := by
        rw [← he₀end]; exact (hQmem e₀ he₀S).mp hmem
      exact hu_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hedge)
    refine ⟨insert e₀ Q, insert_subset he₀S hQS, ?_, ?_⟩
    · intro e heS
      simp only [mem_insert]
      rw [hQmem e heS, SimpleGraph.Walk.edges_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inl he₀end
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (hT.ends_injOn heS he₀S (h.trans he₀end.symm))
        · exact Or.inr h
    · intro x
      rw [G.deg_insert_of_notMem he₀_notQ x, hQdeg x, SimpleGraph.Walk.support_cons]
      simp only [he₀end, Sym2.mem_iff, List.mem_cons, huw_ne, ↓reduceIte]
      by_cases hvw : v = w
      · subst hvw
        have hq_nil : q = .nil := by
          cases q with
          | nil => rfl
          | cons _ r =>
            have hnd := hq_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd r.end_mem_support hnd.1
        subst hq_nil
        by_cases hxu : x = u
        · subst hxu; simp [huv_ne]
        · by_cases hxv : x = v
          · subst hxv; simp [hxu]
          · simp [hxu, hxv]
      · simp only [hvw, ↓reduceIte]
        by_cases hxu : x = u
        · subst hxu; simp [huv_ne, huw_ne, hu_not]
        · by_cases hxv : x = v
          · subst hxv; simp [hxu, hvw, q.start_mem_support]
          · by_cases hxw : x = w
            · subst hxw; simp [hxu, hxv]
            · simp [hxu, hxv, hxw]

/-- Exact degree formula for the fundamental cycle `fundCycle S f` of a spanning tree `S` and
an edge `f ∉ S`: every vertex has degree `2` or `0`, and both endpoints of `f` have degree `2`. -/
theorem fundCycle_deg_endpoints [DecidableEq V] (G : Multigraph V E) {S : Finset E}
    (hT : G.IsSpanningTree S) {f : E} (hf : f ∉ S) {a b : V} (hfend : G.ends f = s(a, b)) :
    G.deg (G.fundCycle S f) a = 2 ∧ G.deg (G.fundCycle S f) b = 2 ∧
      ∀ v : V, G.deg (G.fundCycle S f) v = 0 ∨ G.deg (G.fundCycle S f) v = 2 := by
  classical
  have hab : a ≠ b := fun h => G.loopless f (by rw [hfend, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  obtain ⟨p, hp⟩ := (hT.1 a b).exists_isPath
  obtain ⟨P, hPS, hPmem, hPdeg⟩ := hT.walk_edges_deg p hp
  have hfc : G.fundCycle S f = insert f P := by
    ext e
    by_cases hef : e = f
    · subst hef
      simp [G.mem_fundCycle_self hT hf]
    · have hmem_fc : e ∈ G.fundCycle S f ↔ e ∈ S ∧ ¬ (G.toSimpleGraph (S.erase e)).Reachable a b := by
        constructor
        · intro hm
          have hsub := G.fundCycle_subset S f hm
          rcases mem_insert.mp hsub with rfl | heS
          · exact absurd rfl hef
          · exact ⟨heS, (G.mem_fundCycle_iff_of_mem hT hf hfend heS).mp hm⟩
        · rintro ⟨heS, hnr⟩
          exact (G.mem_fundCycle_iff_of_mem hT hf hfend heS).mpr hnr
      rw [hmem_fc, mem_insert, or_iff_right hef]
      constructor
      · rintro ⟨heS, hnr⟩
        rw [hPmem e heS]
        by_contra hnot
        have hreach : (G.toSimpleGraph (S.erase e)).Reachable a b := by
          have htrans : ∀ {x y : V} (q : (G.toSimpleGraph S).Walk x y),
              (∀ g ∈ q.edges, g ≠ G.ends e) → (G.toSimpleGraph (S.erase e)).Reachable x y := by
            intro x y q
            induction q with
            | nil => intro _; exact .refl _
            | @cons u v z huv r ih =>
              intro hall
              have hne_end : s(u, v) ≠ G.ends e := hall _ (by simp)
              obtain ⟨e', he'S, he'end⟩ := (G.adj_toSimpleGraph_iff S u v).mp huv
              have he'ne : e' ≠ e := fun h => hne_end (he'end.symm.trans (by rw [h]))
              have hstep : (G.toSimpleGraph (S.erase e)).Reachable u v :=
                SimpleGraph.Adj.reachable ⟨e', mem_erase.mpr ⟨he'ne, he'S⟩, he'end⟩
              exact hstep.trans (ih fun g hg => hall g (by simp [hg]))
          exact htrans p fun g hg heq => hnot (heq ▸ hg)
        exact hnr hreach
      · intro heP
        have heS : e ∈ S := hPS heP
        refine ⟨heS, ?_⟩
        intro hab_er
        have hedge : G.ends e ∈ p.edges := (hPmem e heS).mp heP
        rcases G.exists_ends_pair e with ⟨u, v, _, heend⟩
        have hsplit : ∀ {x y : V} (q : (G.toSimpleGraph S).Walk x y),
            q.IsPath → s(u, v) ∈ q.edges →
            ((G.toSimpleGraph (S.erase e)).Reachable x u ∧ (G.toSimpleGraph (S.erase e)).Reachable v y) ∨
            ((G.toSimpleGraph (S.erase e)).Reachable x v ∧ (G.toSimpleGraph (S.erase e)).Reachable u y) := by
          intro x y q
          induction q with
          | nil => intro _ h; simp at h
          | @cons x₁ x₂ z hx r ih =>
            intro hqp hmem
            have hnodup : (SimpleGraph.Walk.cons hx r).edges.Nodup := hqp.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            have htrans : ∀ {w₁ w₂ : V} (t : (G.toSimpleGraph S).Walk w₁ w₂),
                s(u, v) ∉ t.edges → (G.toSimpleGraph (S.erase e)).Reachable w₁ w₂ := by
              intro w₁ w₂ t
              induction t with
              | nil => intro _; exact .refl _
              | @cons a₁ a₂ b₁ ha₁ r₁ ih₁ =>
                intro hnot_t
                obtain ⟨e', he'S, he'end⟩ := (G.adj_toSimpleGraph_iff S a₁ a₂).mp ha₁
                have hne_end : s(a₁, a₂) ≠ s(u, v) := fun h => hnot_t (by simp [h])
                have he'ne : e' ≠ e := fun h => hne_end (he'end.symm.trans (by rw [h, heend]))
                have hstep₁ : (G.toSimpleGraph (S.erase e)).Reachable a₁ a₂ :=
                  SimpleGraph.Adj.reachable ⟨e', mem_erase.mpr ⟨he'ne, he'S⟩, he'end⟩
                exact hstep₁.trans (ih₁ fun hm => hnot_t (by simp [hm]))
            rcases hmem with hhead | htail
            · have hr_not : s(u, v) ∉ r.edges := by rw [hhead]; exact hnodup.1
              have hr_reach := htrans r hr_not
              rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨.refl _, hr_reach⟩
              · exact Or.inr ⟨.refl _, hr_reach⟩
            · have hne_head : s(x₁, x₂) ≠ s(u, v) := fun h => hnodup.1 (h ▸ htail)
              obtain ⟨e', he'S, he'end⟩ := (G.adj_toSimpleGraph_iff S x₁ x₂).mp hx
              have he'ne : e' ≠ e := fun h => hne_head (he'end.symm.trans (by rw [h, heend]))
              have hstep : (G.toSimpleGraph (S.erase e)).Reachable x₁ x₂ :=
                SimpleGraph.Adj.reachable ⟨e', mem_erase.mpr ⟨he'ne, he'S⟩, he'end⟩
              rcases ih hqp.of_cons htail with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨hstep.trans h1, h2⟩
              · exact Or.inr ⟨hstep.trans h1, h2⟩
        rcases hsplit p hp (heend ▸ hedge) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hT.not_reachable_erase heS heend (h1.symm.trans (hab_er.trans h2.symm))
        · exact hT.not_reachable_erase heS heend (h2.trans (hab_er.symm.trans h1))
  have hfP : f ∉ P := fun h => hf (hPS h)
  rw [hfc]
  refine ⟨?_, ?_, ?_⟩
  · rw [G.deg_insert_of_notMem hfP a, hPdeg a]; simp [hfend, hab]
  · rw [G.deg_insert_of_notMem hfP b, hPdeg b]; simp [hfend, hab]
  · intro v
    rw [G.deg_insert_of_notMem hfP v, hPdeg v]
    by_cases hva : v = a
    · subst hva; right; simp [hfend, hab]
    · by_cases hvb : v = b
      · subst hvb; right; simp [hfend, hab]
      · have hvf : v ∉ G.ends f := by simp [hfend, Sym2.mem_iff, hva, hvb]
        by_cases hvs : v ∈ p.support
        · right; simp [hab, hva, hvb, hvf, hvs]
        · left; simp [hab, hva, hvb, hvf, hvs]

/-- For a spanning tree `S` and `f ∉ S` with `x ∈ G.ends f`, there is a unique edge
`e ∈ (G.fundCycle S f).erase f` incident to `x`. -/
theorem fundCycle_existsUnique_other_inc [DecidableEq V] (G : Multigraph V E) {S : Finset E}
    (hT : G.IsSpanningTree S) {f : E} (hf : f ∉ S) {x : V} (hx : x ∈ G.ends f) :
    ∃! e : E, e ∈ (G.fundCycle S f).erase f ∧ x ∈ G.ends e := by
  have hfc_f : f ∈ G.fundCycle S f := G.mem_fundCycle_self hT hf
  have hdeg2 : G.deg (G.fundCycle S f) x = 2 :=
    (G.fundCycle_deg_endpoints hT hf (G.ends_eq_mk_other f x hx)).1
  have hdeg1 : G.deg ((G.fundCycle S f).erase f) x = 1 := by
    have := G.deg_erase_mem_eq hfc_f hx
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdeg1
  refine ⟨e, ?_, ?_⟩
  · have hm : e ∈ G.incEdges ((G.fundCycle S f).erase f) x := by rw [he]; exact mem_singleton_self e
    exact mem_incEdges.mp hm
  · intro e' he'
    have hm : e' ∈ G.incEdges ((G.fundCycle S f).erase f) x := mem_incEdges.mpr he'
    rw [he] at hm
    exact mem_singleton.mp hm

end SpanningTree

/-! ### Hamilton cycles and unordered Hamilton decompositions -/

section Hamilton

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A Hamilton cycle in a loopless multigraph: connected and 2-regular on `V` (for `|V| ≥ 2`). -/
def IsHamiltonCycle (G : Multigraph V E) (C : Finset E) : Prop :=
  (G.toSimpleGraph C).Connected ∧ ∀ v : V, G.deg C v = 2

omit [DecidableEq E] in
lemma IsHamiltonCycle.card_eq {G : Multigraph V E} {C : Finset E} (hC : G.IsHamiltonCycle C) :
    C.card = Fintype.card V := by
  have hs := G.sum_deg_eq_two_mul_card C
  have h2 : ∑ v : V, G.deg C v = 2 * Fintype.card V := by
    rw [sum_congr rfl fun v _ => hC.2 v, sum_const, card_univ, smul_eq_mul, mul_comm]
  omega

/-- Deleting any single edge from a Hamilton cycle yields a spanning tree. -/
theorem IsHamiltonCycle.erase_isSpanningTree {G : Multigraph V E} {C : Finset E}
    (hC : G.IsHamiltonCycle C) {e : E} (he : e ∈ C) :
    G.IsSpanningTree (C.erase e) := by
  have : Nonempty V := hC.1.nonempty
  rcases G.exists_ends_pair e with ⟨a, b, _, hend⟩
  have hcard : (C.erase e).card + 1 = Fintype.card V := by
    rw [card_erase_add_one he, hC.card_eq]
  refine ⟨?_, hcard⟩
  by_contra hnc
  have hnr : ¬ (G.toSimpleGraph (C.erase e)).Reachable a b := by
    intro hr
    have h1 := G.numComp_insert_of_reachable (S := C.erase e) hend hr
    rw [insert_erase he, (G.numComp_eq_one_iff_connected C).mpr hC.1] at h1
    exact hnc ((G.numComp_eq_one_iff_connected (C.erase e)).mp h1.symm)
  classical
  let A : Finset V := univ.filter fun x => (G.toSimpleGraph (C.erase e)).Reachable a x
  have haA : a ∈ A := by simp [A]
  have hbA : b ∉ A := by simp [A, hnr]
  have hclosed : ∀ e' ∈ C.erase e, ∀ u ∈ A, ∀ v, G.ends e' = s(u, v) → v ∈ A := by
    intro e' he' u hu v he'end
    simp only [A, mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.trans (SimpleGraph.Adj.reachable ⟨e', he', he'end⟩)
  have heven := G.even_sum_deg_of_closed (C.erase e) A hclosed
  have hdeg_a : G.deg (C.erase e) a = 1 := by
    have h1 := G.deg_erase_mem_eq he (by simp [hend] : a ∈ G.ends e)
    have h2 := hC.2 a
    omega
  have hdeg_other : ∀ x ∈ A.erase a, G.deg (C.erase e) x = 2 := by
    intro x hx
    have hxa : x ≠ a := (mem_erase.mp hx).1
    have hxb : x ≠ b := fun h => hbA (h ▸ mem_of_mem_erase hx)
    have hxnot : x ∉ G.ends e := by simp [hend, Sym2.mem_iff, hxa, hxb]
    rw [G.deg_erase_notMem_eq he hxnot, hC.2 x]
  have hsum : ∑ x ∈ A, G.deg (C.erase e) x = 1 + 2 * (A.erase a).card := by
    rw [← add_sum_erase _ _ haA, hdeg_a, sum_congr rfl hdeg_other, sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-- Adding an edge `e ∉ H` to a spanning tree `H` whose degrees are `2 - 1_{v ∈ e}` yields a
Hamilton cycle containing `e`. -/
theorem IsSpanningTree.insert_isHamiltonCycle {G : Multigraph V E} {H : Finset E}
    (hT : G.IsSpanningTree H) {e : E} (he : e ∉ H)
    (hdeg : ∀ v : V, G.deg H v + (if v ∈ G.ends e then 1 else 0) = 2) :
    G.IsHamiltonCycle (insert e H) := by
  refine ⟨G.connected_mono (subset_insert e H) hT.1, fun v => ?_⟩
  rw [G.deg_insert_of_notMem he v]
  exact hdeg v

/-- A 4-regular loopless multigraph. -/
def IsFourRegular [Fintype E] (G : Multigraph V E) : Prop :=
  ∀ v : V, G.deg univ v = 4

/-- An ordered Hamilton decomposition `(C₁, C₂)` of `G`. -/
def IsOrderedHamDecomp [Fintype E] (G : Multigraph V E) (C₁ C₂ : Finset E) : Prop :=
  Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = univ ∧ G.IsHamiltonCycle C₁ ∧ G.IsHamiltonCycle C₂

/-- An unordered Hamilton decomposition of `G`: a `Sym2 (Finset E)` of two complementary
Hamilton cycles. -/
def IsHamDecomp [Fintype E] (G : Multigraph V E) (D : Sym2 (Finset E)) : Prop :=
  Sym2.lift ⟨fun C₁ C₂ => G.IsOrderedHamDecomp C₁ C₂,
    fun C₁ C₂ => propext
      ⟨fun ⟨hd, hu, h1, h2⟩ => ⟨hd.symm, by rw [union_comm]; exact hu, h2, h1⟩,
       fun ⟨hd, hu, h1, h2⟩ => ⟨hd.symm, by rw [union_comm]; exact hu, h2, h1⟩⟩⟩ D

omit [Fintype V] in
lemma isHamDecomp_mk_iff [Fintype E] (G : Multigraph V E) (C₁ C₂ : Finset E) :
    G.IsHamDecomp s(C₁, C₂) ↔ G.IsOrderedHamDecomp C₁ C₂ := Iff.rfl

lemma IsOrderedHamDecomp.ne [Fintype E] {G : Multigraph V E} {C₁ C₂ : Finset E}
    (hD : G.IsOrderedHamDecomp C₁ C₂) : C₁ ≠ C₂ := by
  intro heq
  subst heq
  have : Nonempty V := hD.2.2.1.1.nonempty
  have h0 : C₁ = ∅ := disjoint_self.mp hD.1
  have hcard := hD.2.2.1.card_eq
  rw [h0, card_empty] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- Bridge from Mathlib's `SimpleGraph V` to a loopless labeled `Multigraph`. -/
def ofSimpleGraph (G : SimpleGraph V) :
    Multigraph V { e : Sym2 V // e ∈ G.edgeSet } where
  ends e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet e.2

end Hamilton

end Multigraph
end Sheehan
