import UniformSquareRootArithmetic
import FourRailsWeight

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- The cardinality lost by erasing before a filter is at most one. -/
theorem filter_erase_loss_le_one (S : Finset V) (a : V) (p : V → Prop)
    [DecidablePred p] :
    (S.filter p).card ≤ ((S.erase a).filter p).card+1 := by
  have hsub : S.filter p ⊆ insert a ((S.erase a).filter p) := by
    intro x hx
    by_cases he : x = a
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he,hx⟩,hp⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem chain_of_nodup_supported (R : V → V → Prop) (S : Finset V)
    (hR : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b) :
    ∀ l : List V, l.Nodup → (∀ a ∈ l, a ∈ S) → l.IsChain R
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a::b::t, hn, hS => by
    refine List.isChain_cons_cons.mpr ⟨?_,?_⟩
    · exact hR a (hS a (by simp)) b (hS b (by simp))
        (fun he ↦ (List.nodup_cons.mp hn).1 (by simp [he]))
    · exact chain_of_nodup_supported R S hR (b::t) (List.nodup_cons.mp hn).2
        (fun a ha ↦ hS a (List.mem_cons_of_mem _ ha))

theorem finset_two_distinct_of_two_le (S : Finset V) (hS : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hh := Finset.card_erase_of_mem hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (S.erase x).card by omega)
  obtain ⟨hne,hyS⟩ := Finset.mem_erase.mp hy
  exact ⟨x,hx,y,hyS,Ne.symm hne⟩

def tripleBonus (d : V → ℕ) (p : List V) : ℕ :=
  (p.map (fun a ↦ 2*(d a-1))).sum

/-- Route disjoint triples through a clique with the prescribed head and
tail, while omitting exactly o ordinary vertices. Both contacts of each
hub have the prescribed weight d. -/
theorem weighted_cover_triples (w : V → V → ℕ) (d : V → ℕ)
    (hsym : ∀ a b, w a b = w b a)
    (hd : ∀ a, 1 ≤ d a)
    (o : ℕ) :
    ∀ (p : List V) (L : Finset V) (u v : V), p.Nodup →
    (∀ a ∈ p, a ∉ L) → u ∈ L → v ∈ L → u ≠ v →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → w a b = 1) →
    2*p.length+2+o ≤ L.card →
    (∀ a ∈ p, 2*p.length+2 ≤ (L.filter (fun x ↦ w a x = d a)).card) →
    ∃ t : List V, (u::t).Nodup ∧ (u::t).getLast (by simp) = v ∧
      (∀ a ∈ u::t, a ∈ L ∨ a ∈ p) ∧
      (u::t).length+o = L.card+p.length ∧
      pathWeight w (u::t) = (u::t).length-1+tripleBonus d p := by
  classical
  intro p
  induction p with
  | nil =>
    intro L u v _ _ hu hv huv hlight hsize _
    let L' := (L.erase u).erase v
    have hv' : v ∈ L.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv,hv⟩
    have hcard : L'.card = L.card-2 := by
      change ((L.erase u).erase v).card = _
      rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu]
      omega
    have hchoose : L.card-2-o ≤ L'.card := by omega
    obtain ⟨S,hSub,hS⟩ := Finset.exists_subset_card_eq hchoose
    let t := S.toList
    have htL : ∀ a ∈ t, a ∈ L' := fun a ha ↦ hSub (Finset.mem_toList.mp ha)
    have htu : u ∉ t := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (htL _ h)).2).1 rfl
    have htv : v ∉ t := fun h ↦ (Finset.mem_erase.mp (htL _ h)).1 rfl
    have htN : t.Nodup := Finset.nodup_toList _
    have hpN : (u::(t++[v])).Nodup := by
      exact nodup_snoc (List.nodup_cons.mpr ⟨htu,htN⟩) (by simp [htv,Ne.symm huv])
    have hsup : ∀ a ∈ u::(t++[v]), a ∈ L := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hu
      · rcases List.mem_append.mp ha with ht|hv'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (htL a ht)).2).2
        · have := List.mem_singleton.mp hv'
          subst a
          exact hv
    have hc := chain_of_nodup_supported (fun a b ↦ w a b=1) L hlight _ hpN hsup
    refine ⟨t++[v],hpN,List.getLast_concat (l:=u::t) (a:=v),
      fun a ha ↦ Or.inl (hsup a ha),?_,?_⟩
    · simp only [List.length_cons,List.length_append,List.length_nil,tripleBonus]
      have htlen : t.length = S.card := Finset.length_toList _
      omega
    · simpa [tripleBonus] using pathWeight_of_one_chain w _ hc
  | cons a p ih =>
    intro L u v hnd hdis hu hv huv hlight hs hp
    let P := L.filter (fun x ↦ w a x = d a)
    have hpC : 2*(a::p).length+2 ≤ P.card := hp a (by simp)
    have hp1 := filter_erase_loss_le_one L u (fun x ↦ w a x=d a)
    have hp2 := filter_erase_loss_le_one (L.erase u) v (fun x ↦ w a x=d a)
    have hp3 : 2 ≤ (((L.erase u).erase v).filter (fun x ↦ w a x=d a)).card := by
      change 2*(a::p).length+2 ≤ (L.filter (fun x ↦ w a x=d a)).card at hpC
      simp only [List.length_cons] at hpC
      omega
    obtain ⟨x,hx,y,hy,hxy⟩ := finset_two_distinct_of_two_le _ hp3
    obtain ⟨hxLraw,hxa⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyLraw,hya⟩ := Finset.mem_filter.mp hy
    have hxv := (Finset.mem_erase.mp hxLraw).1
    obtain ⟨hxu,hxL⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hxLraw).2
    have hyv := (Finset.mem_erase.mp hyLraw).1
    obtain ⟨hyu,hyL⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hyLraw).2
    let L' := (L.erase u).erase x
    have hsub : L' ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hLR : L'.card = L.card-2 := by
      change ((L.erase u).erase x).card = _
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxu,hxL⟩),
        Finset.card_erase_of_mem hu]
      omega
    have hy' : y ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm hxy,Finset.mem_erase.mpr ⟨hyu,hyL⟩⟩
    have hv' : v ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm hxv,Finset.mem_erase.mpr ⟨Ne.symm huv,hv⟩⟩
    obtain ⟨t,htN,htE,htS,htC,htW⟩ := ih L' y v (List.nodup_cons.mp hnd).2
      (fun b hb hL ↦ hdis b (List.mem_cons_of_mem _ hb) (hsub hL))
      hy' hv' hyv (fun b hb c hc hn ↦ hlight b (hsub hb) c (hsub hc) hn)
      (by simp only [List.length_cons] at hs; omega)
      (by
        intro b hb
        have hp0 := hp b (List.mem_cons_of_mem _ hb)
        have hh1 := filter_erase_loss_le_one L u (fun z ↦ w b z=d b)
        have hh2 := filter_erase_loss_le_one (L.erase u) x (fun z ↦ w b z=d b)
        change 2*p.length+2 ≤ (((L.erase u).erase x).filter (fun z ↦ w b z=d b)).card
        simp only [List.length_cons] at hp0
        omega)
    have haL : a ∉ L := hdis a (by simp)
    have haP : a ∉ p := (List.nodup_cons.mp hnd).1
    have huP : u ∉ p := fun hm ↦ hdis u (List.mem_cons_of_mem _ hm) hu
    have hxP : x ∉ p := fun hm ↦ hdis x (List.mem_cons_of_mem _ hm) hxL
    have haN : a ∉ y::t := fun hm ↦ (htS a hm).elim (fun h ↦ haL (hsub h)) haP
    have hxN : x ∉ y::t := fun hm ↦ (htS x hm).elim (fun h ↦ (Finset.mem_erase.mp h).1 rfl) hxP
    have huN : u ∉ y::t := fun hm ↦ (htS u hm).elim
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl) huP
    have hax : x ≠ a := fun e ↦ haL (e ▸ hxL)
    have hau : u ≠ a := fun e ↦ haL (e ▸ hu)
    refine ⟨x::a::y::t, List.nodup_cons.mpr ⟨by simp [Ne.symm hxu,hau,huN],
        List.nodup_cons.mpr ⟨by simp [hax,hxN],List.nodup_cons.mpr ⟨haN,htN⟩⟩⟩,
      ?_,?_,?_,?_⟩
    · simpa only [List.getLast_cons_cons] using htE
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl|rfl|rfl|hb
      · exact Or.inl hu
      · exact Or.inl hxL
      · exact Or.inr (by simp)
      · have h := htS b (List.mem_cons.mpr hb)
        exact h.elim (fun z ↦ Or.inl (hsub z)) (fun z ↦ Or.inr (List.mem_cons_of_mem _ z))
    · simp only [List.length_cons] at *
      omega
    · have hux := hlight u hu x hxL (Ne.symm hxu)
      have hxa' : w x a = d a := (hsym _ _).trans hxa
      have hd' := hd a
      simp only [pathWeight_cons₂,hux,hxa',hya,htW,tripleBonus,List.map_cons,
        List.sum_cons,List.length_cons]
      omega

#print axioms weighted_cover_triples
end StrongCliqueWeighted
