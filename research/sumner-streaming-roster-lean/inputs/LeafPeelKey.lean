import CenterKey
import Lean.Elab.Tactic.Omega

namespace SumnerUnrooted
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Neighbors among the currently present vertices. -/
noncomputable def activeNeighbors (G : SimpleGraph V) (s : Finset V) (p : V) : Finset V := by
  classical exact s.filter (G.Adj p)

/-- Simultaneously remove every vertex of current degree at most one. -/
noncomputable def peel (G : SimpleGraph V) (s : Finset V) : Finset V := by
  classical exact s.filter (fun p => 1 < (activeNeighbors G s p).card)

theorem mem_peel (G : SimpleGraph V) (s : Finset V) (p : V) :
    p ∈ peel G s ↔ p ∈ s ∧ 1 < (activeNeighbors G s p).card := by
  classical simp [peel]

theorem peel_subset (G : SimpleGraph V) (s : Finset V) : peel G s ⊆ s :=
  fun x hx => (mem_peel G s x).mp hx |>.1

theorem neigh_map (F : G ≃g H) (s : Finset V) (p : V) :
    (activeNeighbors G s p).map F.toEquiv.toEmbedding =
      activeNeighbors H (s.map F.toEquiv.toEmbedding) (F p) := by
  classical
  ext y
  rw [← F.apply_symm_apply y]
  change (F.toEquiv.toEmbedding (F.symm y) ∈ _ ↔ F.toEquiv.toEmbedding (F.symm y) ∈ _)
  simp only [activeNeighbors, Finset.mem_map', Finset.mem_filter]
  exact and_congr_right (fun _ => F.map_rel_iff.symm)

theorem peel_map (F : G ≃g H) (s : Finset V) :
    (peel G s).map F.toEquiv.toEmbedding = peel H (s.map F.toEquiv.toEmbedding) := by
  classical
  ext y
  rw [← F.apply_symm_apply y]
  change (F.toEquiv.toEmbedding (F.symm y) ∈ _ ↔ F.toEquiv.toEmbedding (F.symm y) ∈ _)
  simp only [Finset.mem_map', mem_peel]
  change _ ∧ 1 < (activeNeighbors G s (F.symm y)).card ↔
    _ ∧ 1 < (activeNeighbors H (s.map F.toEquiv.toEmbedding) (F (F.symm y))).card
  rw [← neigh_map, Finset.card_map]

noncomputable def peelUntil (G : SimpleGraph V) : Nat → Finset V → Finset V
  | 0, s => s
  | k+1, s => if s.card ≤ 2 then s else peelUntil G k (peel G s)

theorem peelUntil_map (F : G ≃g H) (n : Nat) (s : Finset V) :
    (peelUntil G n s).map F.toEquiv.toEmbedding =
      peelUntil H n (s.map F.toEquiv.toEmbedding) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [peelUntil, Finset.card_map]
    split
    · rfl
    · rw [ih, peel_map]

/-- The whole current neighbor set of an induced vertex is precisely the
ambient finite active-neighbor filter. -/
noncomputable def inducedNeighborsEquiv (G : SimpleGraph V) (s : Finset V) (p : ↑s) :
    (G.induce (↑s : Set V)).neighborSet p ≃ activeNeighbors G s p.val where
  toFun x := ⟨x.val.val, by classical exact Finset.mem_filter.mpr ⟨x.val.property,x.property⟩⟩
  invFun x := by
    classical
    have hx := Finset.mem_filter.mp x.property
    exact ⟨⟨x.val,hx.1⟩,hx.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem induced_degree (G : SimpleGraph V) (s : Finset V) (p : ↑s)
    [Fintype ↑((G.induce (↑s : Set V)).neighborSet p)] :
    (G.induce (↑s : Set V)).degree p = (activeNeighbors G s p.val).card := by
  classical
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (inducedNeighborsEquiv G s p),
    Fintype.card_coe]

theorem not_peeled_subsingleton (G : SimpleGraph V) (s : Finset V) (p : ↑s)
    (h : p.val ∉ peel G s) :
    ((G.induce (↑s : Set V)).neighborSet p).Subsingleton := by
  classical
  have hn : (activeNeighbors G s p.val).card ≤ 1 := by
    have hh : ¬ 1 < (activeNeighbors G s p.val).card := fun hh =>
      h ((mem_peel G s p.val).mpr ⟨p.property,hh⟩)
    omega
  intro x hx y hy
  have a : (inducedNeighborsEquiv G s p ⟨x,hx⟩).val ∈ activeNeighbors G s p.val :=
    (inducedNeighborsEquiv G s p ⟨x,hx⟩).property
  have b : (inducedNeighborsEquiv G s p ⟨y,hy⟩).val ∈ activeNeighbors G s p.val :=
    (inducedNeighborsEquiv G s p ⟨y,hy⟩).property
  exact congrArg Subtype.val ((inducedNeighborsEquiv G s p).injective
    (Subtype.ext (Finset.card_le_one.mp hn _ a _ b)))

private def nestedInduceIso (G : SimpleGraph V) (s t : Finset V) (ht : t ⊆ s) :
    ((G.induce (↑s : Set V)).induce {x : ↑s | x.val ∈ t}) ≃g G.induce (↑t : Set V) where
  toEquiv :=
    { toFun x := ⟨x.val.val,x.property⟩
      invFun x := ⟨⟨x.val,ht x.property⟩,x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_rel_iff' := by intro x y; rfl

theorem peel_preconnected (G : SimpleGraph V) (s : Finset V)
    (con : (G.induce (↑s : Set V)).Preconnected) :
    (G.induce (↑(peel G s) : Set V)).Preconnected := by
  have h := con.induce_of_degree_eq_one
    (s := {x : ↑s | x.val ∈ peel G s}) (fun x hx => not_peeled_subsingleton G s x hx)
  let E := nestedInduceIso G s (peel G s) (peel_subset G s)
  intro x y
  obtain ⟨w⟩ := h (E.symm x) (E.symm y)
  exact ⟨(w.map E.toHom).copy (E.apply_symm_apply x) (E.apply_symm_apply y)⟩

private theorem low_degree_card (K : SimpleGraph W) [Fintype W]
    (con : K.Preconnected) (h : ∀ p, (K.neighborSet p).Subsingleton) :
    Fintype.card W ≤ 2 := by
  classical
  by_contra contra
  have ht : 1 < Fintype.card W := by omega
  letI := Fintype.one_lt_card_iff_nontrivial.mp ht
  obtain ⟨x,y,ne⟩ := exists_pair_ne W
  obtain ⟨w⟩ := con x y
  have hn : ∃ z, K.Adj x z := by
    cases w with
    | nil => exact (ne rfl).elim
    | @cons _ z _ ha _ => exact ⟨z,ha⟩
  obtain ⟨z,hz⟩ := hn
  have stay : ∀ {u v}, (u = x ∨ u = z) → K.Adj u v → v = x ∨ v = z := by
    intro u v hu huv
    rcases hu with hu | hu
    · rw [hu] at huv
      exact Or.inr (h x huv hz)
    · rw [hu] at huv
      exact Or.inl (h z huv hz.symm)
  have walkStay : ∀ {u v}, K.Walk u v → (u = x ∨ u = z) → v = x ∨ v = z := by
    intro u v ww
    induction ww with
    | nil => exact id
    | cons ha _ ih => exact fun hu => ih (stay hu ha)
  have eq : (Finset.univ : Finset W) = {x,z} := by
    ext q
    have qr : q = x ∨ q = z := walkStay (con x q).some (Or.inl rfl)
    simp [qr]
  have hcard := congrArg Finset.card eq
  simp [hz.ne] at hcard
  omega

theorem peel_nonempty (G : SimpleGraph V) (s : Finset V)
    (con : (G.induce (↑s : Set V)).Preconnected) (sz : 2 < s.card) :
    (peel G s).Nonempty := by
  classical
  by_contra hn
  have hsub : ∀ v : ↑s, ((G.induce (↑s : Set V)).neighborSet v).Subsingleton :=
    fun v => not_peeled_subsingleton G s v (fun h => hn ⟨v.val,h⟩)
  have h := low_degree_card _ con hsub
  change Fintype.card (↑s : Type _) ≤ 2 at h
  rw [Fintype.card_coe] at h
  omega

theorem peel_card_lt (G : SimpleGraph V) (s : Finset V) (acyc : G.IsAcyclic)
    (con : (G.induce (↑s : Set V)).Preconnected) (sz : 2 < s.card) :
    (peel G s).card < s.card := by
  classical
  let K := G.induce (↑s : Set V)
  have hs : 1 < Fintype.card (↑s : Type _) := by rw [Fintype.card_coe]; omega
  letI : Nontrivial ↑s := Fintype.one_lt_card_iff_nontrivial.mp hs
  have htree : K.IsTree := ⟨{preconnected := con, nonempty := inferInstance},acyc.induce _⟩
  obtain ⟨p,hp⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hd := induced_degree G s p
  have dl : (activeNeighbors G s p.val).card = 1 := by
    rw [← hd]
    exact hp
  have nep : p.val ∉ peel G s := by simp [mem_peel, dl]
  exact Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
    ⟨peel_subset G s, fun he => nep (he.symm ▸ p.property)⟩)

theorem peelUntil_exact (G : SimpleGraph V) (n : Nat) (s : Finset V)
    (acyc : G.IsAcyclic) (con : (G.induce (↑s : Set V)).Preconnected)
    (ne : s.Nonempty) (sz : s.card ≤ n) :
    (peelUntil G n s).Nonempty ∧ (peelUntil G n s).card ≤ 2 := by
  induction n generalizing s with
  | zero =>
    have he := s.card_pos.mpr ne
    omega
  | succ k ih =>
    by_cases h : s.card ≤ 2
    · simpa [peelUntil,h] using And.intro ne h
    · have hh : 2 < s.card := by omega
      have hr := peel_card_lt G s acyc con hh
      simpa [peelUntil,h] using
        ih (peel G s) (peel_preconnected G s con) (peel_nonempty G s con hh) (by omega)

noncomputable def peeledCenters (G : SimpleGraph V) [Fintype V] : Finset V :=
  peelUntil G (Fintype.card V) Finset.univ

theorem peeledCenters_nonempty [Fintype V] (ht : G.IsTree) :
    (peeledCenters G).Nonempty := by
  classical
  letI : Nonempty V := ht.isConnected.nonempty
  have con : (G.induce (↑(Finset.univ : Finset V) : Set V)).Preconnected := by
    rw [Finset.coe_univ]
    exact ht.isConnected.preconnected.induce_of_degree_eq_one (s:=Set.univ)
      (fun p h => False.elim (h (Set.mem_univ _)))
  exact (peelUntil_exact G _ Finset.univ ht.IsAcyclic con Finset.univ_nonempty (by simp)).1

theorem peeledCenters_iso [Fintype V] [Fintype W] (F : G ≃g H) (p : V) :
    p ∈ peeledCenters G ↔ F p ∈ peeledCenters H := by
  classical
  have sizes := Fintype.card_congr F.toEquiv
  have he : (Finset.univ : Finset V).map F.toEquiv.toEmbedding = (Finset.univ : Finset W) :=
    Finset.map_univ_equiv F.toEquiv
  have eq := peelUntil_map F (Fintype.card V) Finset.univ
  rw [he] at eq
  unfold peeledCenters
  rw [← sizes, ← eq]
  exact (Finset.mem_map' F.toEquiv.toEmbedding).symm

noncomputable def peeledKey [Fintype V] (T : OrientedTree V) : Nat :=
  selectedKey T (fun v => v ∈ peeledCenters T.graph)

theorem peeledKey_iff_iso_reverse [Fintype V] [Fintype W] (T : OrientedTree V) (U : OrientedTree W) :
    peeledKey T = peeledKey U ↔ IsoOrReverse T U :=
  selectedKey_iff_iso_reverse T U _ _ (peeledCenters_nonempty T.tree)
    (peeledCenters_nonempty U.tree) peeledCenters_iso

#print axioms peel_card_lt
#print axioms peelUntil_exact
#print axioms peeledCenters_iso
#print axioms peeledKey_iff_iso_reverse
end SumnerUnrooted
