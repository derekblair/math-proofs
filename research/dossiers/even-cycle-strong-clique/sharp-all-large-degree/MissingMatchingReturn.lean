import MissingPairWords
import SingletonRichPorts

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Use a prescribed outside return word in the same reservoir as
missing-edge paths. Two endpoint conflicts cost at most two matching edges. -/
theorem singleton_matching_return_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (hSZ : Disjoint S Z)
    (N : Finset (Sym2 V)) (hN : EdgeMatching Gᶜ N)
    (hIn : ∀ e ∈ N, ∀ a ∈ e, a ∈ S)
    (D m : ℕ) (hmN : m+2 ≤ N.card)
    (hCap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hSpace : 2*D+3*(m+1) ≤ S.card)
    (hPool : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b →
      m ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (p : List V) (hpA : AnchoredBlock G.Adj S p) (hpN : p.Nodup)
    (hpL : 2 ≤ p.length) (hHead : p.head?=some x) (hLast : p.getLast?=some y)
    (hpOther : ∀ a ∈ p, a ≠ x → a ≠ y → a ∉ S ∪ Z) :
    ∃ r : V, ∃ c : G.Walk r r, c.IsCycle ∧
      c.length+2 = S.card+m+p.length := by
  classical
  obtain ⟨M,hMN,hMC,hM,hxF,hyF⟩ := submatching_avoiding_two Gᶜ N hN x y m hmN
  have hxP : x ∈ p := List.mem_of_mem_head? (by rw [hHead]; rfl)
  have hyP : y ∈ p := List.mem_of_mem_getLast? (by rw [hLast]; rfl)
  have hxy := PathDensity.ends_ne_of_nodup_length hpN hpL hHead hLast
  obtain ⟨P,hPL,hFlat,hPN,hPA,hPI,hFoot,hExact⟩ :=
    missing_matching_word_pack_exact G S Z hSZ M hM (fun e he ↦ hIn e (hMN he))
      (by rw [hMC]; exact hPool)
  have hFreeP (a : V) (ha : FreeOf M a) (haS : a ∈ S) : a ∉ P.flatten := by
    intro h
    have haF := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h,haS⟩
    obtain ⟨e,he,hae⟩ := hExact a haF
    exact ha e he hae
  have hXP := hFreeP x hxF hx
  have hYP := hFreeP y hyF hy
  have hDis : ∀ a ∈ p, a ∉ P.flatten := by
    intro a ha h
    by_cases hax : a = x
    · exact hXP (hax ▸ h)
    by_cases hay : a = y
    · exact hYP (hay ▸ h)
    exact hpOther a ha hax hay (hPI a h)
  have hPP : (p::P).flatten.Nodup := by
    change (p++P.flatten).Nodup
    exact List.nodup_append.mpr ⟨hpN,hPN,fun a ha b hb he ↦ hDis a ha (he.symm ▸ hb)⟩
  let F := (p::P).flatten.toFinset
  let R := S \ F
  have hEq : F∩S = insert x (insert y (P.flatten.toFinset∩S)) := by
    ext a
    simp only [F,List.flatten_cons,Finset.mem_inter,List.mem_toFinset,List.mem_append,Finset.mem_insert]
    constructor
    · rintro ⟨ha|ha,haS⟩
      · by_cases hax : a = x
        · exact Or.inl hax
        by_cases hay : a = y
        · exact Or.inr (Or.inl hay)
        exact (hpOther a ha hax hay (Finset.mem_union_left _ haS)).elim
      · exact Or.inr (Or.inr ⟨ha,haS⟩)
    · rintro (rfl|rfl|⟨ha,haS⟩)
      · exact ⟨Or.inl hxP,hx⟩
      · exact ⟨Or.inl hyP,hy⟩
      · exact ⟨Or.inr ha,haS⟩
  have hy0 : y ∉ P.flatten.toFinset∩S := fun h ↦ hYP (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
  have hx0 : x ∉ insert y (P.flatten.toFinset∩S) := by
    intro h
    rcases Finset.mem_insert.mp h with he | h
    · exact hxy he
    · exact hXP (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
  have hR : R.card+(2*m+2) = S.card := by
    have h := Finset.card_sdiff_add_card_inter S F
    rw [Finset.inter_comm S F,hEq,Finset.card_insert_of_notMem hx0,
      Finset.card_insert_of_notMem hy0,hFoot,hMC] at h
    exact h
  obtain ⟨W,hW⟩ := endword_lift G S (p::P) hPP (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨hpA,hpL⟩
    · obtain ⟨h1,h2⟩ := hPA w hw
      exact ⟨h1,by omega⟩)
  cases W with
  | nil => simp at hW
  | cons u t =>
    have ht : t.length = m := by
      have h := congrArg List.length hW
      simpa [hPL,hMC] using h
    obtain ⟨c,hC,hCL⟩ := singleton_chain_cycle G S R Finset.sdiff_subset
      D hCap u t (by omega) (hW.symm ▸ hPP) (by
        intro a ha hR'
        rw [hW] at ha
        exact (Finset.mem_sdiff.mp hR').2 (List.mem_toFinset.mpr ha))
    rw [hW,List.flatten_cons,List.length_append,hFlat,hMC] at hCL
    exact ⟨u.first,c,hC,by omega⟩

#print axioms singleton_matching_return_cycle
end StrongCliqueWeighted
