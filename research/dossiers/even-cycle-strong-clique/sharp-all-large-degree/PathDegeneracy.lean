import MissingHeavyPath
import InternalEdges

namespace StrongCliqueWeighted

variable {V : Type*} [DecidableEq V]

/-- A minimum degree of at least d+1 in a finite set allows greedy
construction of a simple path on d+2 vertices. -/
theorem exists_chain_of_min_degree (A : V → V → Prop) [DecidableRel A]
    (hloop : ∀ a, ¬ A a a) (hsym : ∀ a b, A a b → A b a)
    (S : Finset V) (hS : S.Nonempty) (d : ℕ)
    (hdeg : ∀ a ∈ S, d+1 ≤ (S.filter (A a)).card) :
    ∃ l : List V, l.Nodup ∧ l.IsChain A ∧ (∀ a ∈ l, a ∈ S) ∧ l.length = d+2 := by
  have aux : ∀ j ≤ d+1, ∃ a : V, ∃ t : List V,
      (a::t).Nodup ∧ (a::t).IsChain A ∧
        (∀ b ∈ a::t, b ∈ S) ∧ (a::t).length = j+1 := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨a, ha⟩ := hS
      exact ⟨a, [], by simp, by simp, by simpa using ha, by simp⟩
    | succ j ih =>
      intro hJ
      obtain ⟨a,t,hn,hp,hmem,hlen⟩ := ih (by omega)
      have hdr := hdeg a (hmem a (by simp))
      have hex : ∃ b ∈ S.filter (A a), b ∉ a::t := by
        by_contra he
        have hsub : S.filter (A a) ⊆ t.toFinset := by
          intro b hb
          have hbl : b ∈ a::t := by
            by_contra h
            exact he ⟨b,hb,h⟩
          rcases List.mem_cons.mp hbl with rfl | hm
          · exact (hloop _ (Finset.mem_filter.mp hb).2).elim
          · simpa using hm
        have hct := Finset.card_le_card hsub
        have ht : t.toFinset.card ≤ t.length := List.toFinset_card_le t
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨b,hb,hbnew⟩ := hex
      obtain ⟨hbS,hab⟩ := Finset.mem_filter.mp hb
      refine ⟨b,a::t,List.nodup_cons.mpr ⟨hbnew,hn⟩,
        List.isChain_cons_cons.mpr ⟨hsym a b hab,hp⟩,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hbS
        · exact hmem c hc
      · simp only [List.length_cons] at *
        omega
  obtain ⟨a,t,hn,hp,hm,hl⟩ := aux (d+1) (by omega)
  exact ⟨a::t,hn,hp,hm,by omega⟩

/-- Every nonempty induced subset of a graph without d+2-vertex simple
paths has a vertex of induced degree at most d. -/
theorem low_degree_of_no_chain (A : V → V → Prop) [DecidableRel A]
    (hloop : ∀ a, ¬ A a a) (hsym : ∀ a b, A a b → A b a)
    (S : Finset V) (hS : S.Nonempty) (d : ℕ)
    (hno : ¬ ∃ l : List V, l.Nodup ∧ l.IsChain A ∧
      (∀ a ∈ l, a ∈ S) ∧ l.length = d+2) :
    ∃ a ∈ S, (S.filter (A a)).card ≤ d := by
  by_contra h
  apply hno
  apply exists_chain_of_min_degree A hloop hsym S hS d
  intro a ha
  by_contra hn
  exact h ⟨a,ha,by omega⟩

/-- Low induced degree bounds the edge count by deleting one vertex
at a time. -/
theorem inside_card_le_of_low_degree [Fintype V] (B : SimpleGraph V)
    [DecidableRel B.Adj] (I : Finset V) (d : ℕ)
    (hlo : ∀ S ⊆ I, S.Nonempty → ∃ a ∈ S, (S.filter (B.Adj a)).card ≤ d) :
    (insideEdges B.edgeFinset I).card ≤ I.card * d := by
  classical
  have aux : ∀ n (S : Finset V), S.card = n → S ⊆ I →
      (insideEdges B.edgeFinset S).card ≤ S.card * d := by
    intro n
    induction n with
    | zero =>
      intro S he _
      have hs : S = ∅ := Finset.card_eq_zero.mp he
      subst S
      have he : insideEdges B.edgeFinset ∅ = ∅ := by
        ext e
        induction e using Sym2.ind with
        | h a b =>
          constructor
          · intro h
            exact (Finset.notMem_empty a ((mem_insideEdges.mp h).2 a (by simp))).elim
          · simp
      simp [he]
    | succ n ih =>
      intro S he hS
      obtain ⟨a, ha, hlo'⟩ := hlo S hS (Finset.card_pos.mp (by omega))
      let T := S.erase a
      have haT : a ∉ T := by simp [T]
      have hST : insert a T = S := Finset.insert_erase ha
      have hTc : T.card = n := by
        have hh := Finset.card_insert_of_notMem haT
        rw [hST,he] at hh
        omega
      have hTI : T ⊆ I := (Finset.erase_subset a S).trans hS
      have hbound := ih T hTc hTI
      let f : V ↪ Sym2 V := ⟨fun b ↦ s(a,b), by
        intro b c he
        rcases Sym2.eq_iff.mp he with h | h
        · exact h.2
        · exact h.2.trans h.1⟩
      have hj : incEdges B.edgeFinset a ∩ hitEdges B.edgeFinset T ⊆
          (S.filter (B.Adj a)).map f := by
        intro e he
        obtain ⟨heE,hae⟩ := mem_incEdges.mp (Finset.mem_inter.mp he).1
        obtain ⟨_, b, hbT, hbe⟩ := mem_hitEdges.mp (Finset.mem_inter.mp he).2
        have hne : a ≠ b := fun he ↦ haT (he.symm ▸ hbT)
        have heb : e = s(a,b) := by
          induction e using Sym2.ind with
          | h x y =>
            rcases Sym2.mem_iff.mp hae with hax | hay <;>
              rcases Sym2.mem_iff.mp hbe with hbx | hby
            · exact (hne (hax.trans hbx.symm)).elim
            · subst x; subst y; rfl
            · subst x; subst y; exact Sym2.eq_swap
            · exact (hne (hay.trans hby.symm)).elim
        exact Finset.mem_map.mpr ⟨b,
          Finset.mem_filter.mpr ⟨Finset.erase_subset a S hbT,
            SimpleGraph.mem_edgeFinset.mp (heb ▸ heE)⟩,heb.symm⟩
      have hjc := Finset.card_le_card hj
      rw [Finset.card_map] at hjc
      rw [← hST, inside_insert B.edgeFinset T a haT (ambient_no_diagonal B)]
      have hu := Finset.card_union_le (insideEdges B.edgeFinset T)
        (incEdges B.edgeFinset a ∩ hitEdges B.edgeFinset T)
      rw [Finset.card_insert_of_notMem haT, Nat.add_mul]
      simp only [Nat.one_mul]
      omega
  exact aux I.card I rfl (Finset.Subset.refl _)

theorem inside_compl_add_inside [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (I : Finset V) :
    (insideEdges Gᶜ.edgeFinset I).card + (insideEdges G.edgeFinset I).card =
      I.card.choose 2 := by
  classical
  have he : insideEdges Gᶜ.edgeFinset I =
      internalPairs I \ insideEdges G.edgeFinset I := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_sdiff,mem_insideEdges,mem_internalPairs]
      constructor
      · rintro ⟨he,hI⟩
        have h := (SimpleGraph.compl_adj G a b).mp (SimpleGraph.mem_edgeFinset.mp he)
        exact ⟨⟨hI, by simpa using h.1⟩, fun ha ↦ h.2 (SimpleGraph.mem_edgeFinset.mp ha.1)⟩
      · rintro ⟨⟨hI,hnd⟩,hn⟩
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.compl_adj G a b).mpr ⟨?_,?_⟩),hI⟩
        · simpa using hnd
        · exact fun ha ↦ hn ⟨SimpleGraph.mem_edgeFinset.mpr ha,hI⟩
  have hs := insideEdges_subset_internalPairs G I
  have hc := Finset.card_le_card hs
  rw [he,Finset.card_sdiff_of_subset hs]
  rw [internalPairs_card I] at hc ⊢
  omega

/-- Elementary complement-edge bound on the large heavy core. -/
theorem heavy_core_complement_edge_bound [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (I Z : Finset V) (k : ℕ) (hk : 3 ≤ k) (hq : k < I.card)
    (hI : I.card ≤ 2*k-1) (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    I.card.choose 2 ≤ (insideEdges G.edgeFinset I).card + I.card*(2*k-1-I.card) := by
  classical
  let d := 2*k-1-I.card
  have hcount := inside_compl_add_inside G I
  have hup : (insideEdges Gᶜ.edgeFinset I).card ≤ I.card*d := by
    apply inside_card_le_of_low_degree
    intro S hSI hS
    apply low_degree_of_no_chain Gᶜ.Adj (fun _ h ↦ h.ne rfl)
      (fun _ _ h ↦ h.symm) S hS d
    rintro ⟨p,hn,hchain,hmem,hlen⟩
    let l := p.attach.map
      (fun a ↦ (⟨a.val, hSI (hmem a.val a.property)⟩ : {x : V // x ∈ I}))
    have hmap : l.map Subtype.val = p := by
      change List.map Subtype.val (List.map _ p.attach) = p
      rw [List.map_map]
      change p.attach.map (fun i ↦ id i.val) = p
      rw [List.attach_map_val, List.map_id]
    have hnd : l.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hn)
    have hmissing : l.IsChain (fun a b ↦ ¬ G.Adj a.val b.val) := by
      rw [← List.isChain_map (R := fun a b ↦ ¬ G.Adj a b) Subtype.val, hmap]
      exact hchain.imp (fun a b h ↦ (SimpleGraph.compl_adj G a b).mp h |>.2)
    have hl : l.length = d+2 := by
      rw [← hmap,List.length_map] at hlen
      exact hlen
    have hab := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k hk hq hI
      hIZ hheavy hno l hnd hmissing
    dsimp [d] at hl
    omega
  dsimp [d] at hup
  omega

#print axioms low_degree_of_no_chain
#print axioms inside_card_le_of_low_degree
#print axioms heavy_core_complement_edge_bound
end StrongCliqueWeighted
