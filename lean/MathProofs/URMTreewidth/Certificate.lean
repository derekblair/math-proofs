import MathProofs.URMTreewidth.Kotzig
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Global Bottleneck Rank Certificate Equivalence

Characterizes uniquely restricted matchings via bottleneck rank certificates:
a matching `M` of `G` is uniquely restricted if and only if there exists a rational rank
assignment `r : V → ℚ`, constant on each matched edge, such that for every `s(u, v) ∈ M`
no path in `G[satVerts M] - s(u, v)` connects `u` and `v` using only vertices of rank
at least `r u` (`exists_rankCert_iff_isUniquelyRestricted`).
-/

namespace URMTreewidth

open Finset Relation

section Reach

variable {V : Type*}

/-- One step of threshold-`τ` reachability using edges in `E` inside vertex set `S`. -/
def ReachStep (G : SimpleGraph V) (E : Set (Sym2 V)) (S : Finset V) (r : V → ℚ) (τ : ℚ)
    (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ s(a, b) ∈ E ∧ G.Adj a b ∧ τ ≤ r a ∧ τ ≤ r b

/-- Threshold-`τ` reachability between `u` and `v` using edges in `E` and vertices in `S`
of rank at least `τ`. -/
def ReachAt (G : SimpleGraph V) (E : Set (Sym2 V)) (S : Finset V) (r : V → ℚ) (τ : ℚ)
    (u v : V) : Prop :=
  ReflTransGen (ReachStep G E S r τ) u v

theorem ReachAt.symm {G : SimpleGraph V} {E : Set (Sym2 V)} {S : Finset V} {r : V → ℚ} {τ : ℚ}
    {u v : V} (h : ReachAt G E S r τ u v) : ReachAt G E S r τ v u := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact (ReflTransGen.single
      ⟨hs.2.1, hs.1, by rw [Sym2.eq_swap]; exact hs.2.2.1, hs.2.2.2.1.symm,
        hs.2.2.2.2.2, hs.2.2.2.2.1⟩).trans ih

theorem ReachAt.mono {G : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)} {S₁ S₂ : Finset V}
    {r : V → ℚ} {τ₁ τ₂ : ℚ} {u v : V}
    (hE : E₁ ⊆ E₂) (hS : S₁ ⊆ S₂) (hτ : τ₂ ≤ τ₁) (h : ReachAt G E₁ S₁ r τ₁ u v) :
    ReachAt G E₂ S₂ r τ₂ u v :=
  ReflTransGen.mono
    (fun _ _ hs => ⟨hS hs.1, hS hs.2.1, hE hs.2.2.1, hs.2.2.2.1,
      hτ.trans hs.2.2.2.2.1, hτ.trans hs.2.2.2.2.2⟩)
    _ _ h

end Reach

section Equivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rational rank assignment `r : V → ℚ` is a bottleneck bridge-peeling certificate for `M`
in `G` if `M` is a matching, `r` agrees on matched pairs, and each matched edge `s(u, v) ∈ M`
has no alternate path between `u` and `v` in `G[satVerts M] - s(u, v)` at threshold `r u`. -/
def IsRankCert (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ) : Prop :=
  IsMatching G M ∧
    (∀ u v, s(u, v) ∈ M → r u = r v) ∧
    (∀ u v, s(u, v) ∈ M → ¬ ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts M) r (r u) u v)

/-- Any matched bridge `e ∈ M` of `G[S]` belongs to every perfect matching `N` of `G[S]`. -/
theorem bridge_mem_every_perfectMatching {G : SimpleGraph V} {S : Finset V}
    {M N : Finset (Sym2 V)} {e : Sym2 V}
    (hM : IsPerfectMatchingOn G S M) (heM : e ∈ M) (hbr : IsBridgeIn G S e)
    (hN : IsPerfectMatchingOn G S N) : e ∈ N := by
  classical
  obtain ⟨u, v, rfl, huS, hvS, -, hnr⟩ := hbr
  let C : Finset V := S.filter fun w => ReflTransGen (SubStep G S s(u, v)) u w
  have huC : u ∈ C := mem_filter.2 ⟨huS, .refl⟩
  have hvC : v ∉ C := fun h => hnr (mem_filter.1 h).2
  have hCsub : C ⊆ S := filter_subset _ _
  have hstep_iff : ∀ a b, a ∈ S → b ∈ S → G.Adj a b → s(a, b) ≠ s(u, v) → (a ∈ C ↔ b ∈ C) := by
    intro a b haS hbS hab hne
    simp only [C, mem_filter]
    constructor
    · rintro ⟨-, hrua⟩
      exact ⟨hbS, hrua.tail ⟨haS, hbS, hab, hne⟩⟩
    · rintro ⟨-, hrub⟩
      exact ⟨haS, hrub.tail ⟨hbS, haS, hab.symm, by rw [Sym2.eq_swap]; exact hne⟩⟩
  -- `M \ {s(u, v)}` restricts to a perfect matching on `C.erase u`, so `C.card` is odd.
  let MC : Finset (Sym2 V) := (M.erase s(u, v)).filter fun f => ∀ w ∈ f, w ∈ C
  have hMC_sat : satVerts MC = C.erase u := by
    ext x
    simp only [mem_satVerts, MC, mem_filter, mem_erase]
    constructor
    · rintro ⟨f, ⟨⟨hne, hfM⟩, hfC⟩, hxf⟩
      refine ⟨?_, hfC x hxf⟩
      rintro rfl
      exact hM.1.2 f hfM s(x, v) heM hne x hxf (by simp)
    · rintro ⟨hxu, hxC⟩
      have hxS : x ∈ S := hCsub hxC
      obtain ⟨y, hxyM, -⟩ := hM.1.exists_partner (hM.2.symm ▸ hxS)
      have hne : s(x, y) ≠ s(u, v) := fun heq => by
        rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact hxu rfl
        · exact hvC hxC
      have hyS : y ∈ S := hM.2 ▸ mem_satVerts.2 ⟨s(x, y), hxyM, by simp⟩
      have hyC : y ∈ C := (hstep_iff x y hxS hyS (hM.1.adj hxyM) hne).1 hxC
      refine ⟨s(x, y), ⟨⟨hne, hxyM⟩, fun w hw => ?_⟩, by simp⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
  have hMC_pm : IsPerfectMatchingOn G (C.erase u) MC :=
    ⟨hM.1.subset ((filter_subset _ _).trans (erase_subset _ _)), hMC_sat⟩
  have hoddC : Odd C.card := by
    obtain ⟨m, hm⟩ := hMC_pm.even_card
    have hc : (C.erase u).card + 1 = C.card := card_erase_add_one huC
    exact ⟨m, by omega⟩
  -- If `s(u, v) ∉ N`, then `N` restricts to a perfect matching on `C`, forcing `Even C.card`.
  by_contra heN
  let NC : Finset (Sym2 V) := N.filter fun f => ∀ w ∈ f, w ∈ C
  have hNC_sat : satVerts NC = C := by
    ext x
    simp only [mem_satVerts, NC, mem_filter]
    constructor
    · rintro ⟨f, ⟨-, hfC⟩, hxf⟩
      exact hfC x hxf
    · intro hxC
      have hxS : x ∈ S := hCsub hxC
      obtain ⟨y, hxyN, -⟩ := hN.1.exists_partner (hN.2.symm ▸ hxS)
      have hne : s(x, y) ≠ s(u, v) := fun heq => heN (heq ▸ hxyN)
      have hyS : y ∈ S := hN.2 ▸ mem_satVerts.2 ⟨s(x, y), hxyN, by simp⟩
      have hyC : y ∈ C := (hstep_iff x y hxS hyS (hN.1.adj hxyN) hne).1 hxC
      refine ⟨s(x, y), ⟨hxyN, fun w hw => ?_⟩, by simp⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
  have hNC_pm : IsPerfectMatchingOn G C NC :=
    ⟨hN.1.subset (filter_subset _ _), hNC_sat⟩
  obtain ⟨m₁, hm₁⟩ := hNC_pm.even_card
  obtain ⟨m₂, hm₂⟩ := hoddC
  omega

/-- Sufficiency: any matching with a bottleneck rank certificate is uniquely restricted. -/
theorem isUniquelyRestricted_of_rankCert {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) : IsUniquelyRestricted G M := by
  suffices h : ∀ k : ℕ, ∀ M : Finset (Sym2 V), M.card = k →
      IsRankCert G M r → IsUniquelyRestricted G M from h M.card M rfl hcert
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M hcard hcert
    by_cases hM : M = ∅
    · subst hM; exact IsUniquelyRestricted.empty G
    have hMne : M.Nonempty := nonempty_iff_ne_empty.2 hM
    have hSne : (satVerts M).Nonempty := by
      obtain ⟨e, he⟩ := hMne
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, mem_satVerts.2 ⟨s(u, v), he, by simp⟩⟩
    -- Pick a vertex `u ∈ satVerts M` minimizing `r u`, and let `v` be its `M`-partner.
    obtain ⟨u, huS, humin⟩ := exists_min_image (satVerts M) r hSne
    obtain ⟨v, huvM, -⟩ := hcert.1.exists_partner huS
    have hvS : v ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huvM, by simp⟩
    -- Since `r u ≤ r w` for all `w ∈ satVerts M`, `s(u, v)` is a bridge of `G[satVerts M]`.
    have hbr : IsBridgeIn G (satVerts M) s(u, v) := by
      refine isBridgeIn_pair.2 ⟨huS, hvS, hcert.1.adj huvM, fun hreach => ?_⟩
      apply hcert.2.2 u v huvM
      refine ReflTransGen.mono (fun a b hs => ?_) _ _ hreach
      exact ⟨hs.1, hs.2.1, ⟨G.mem_edgeSet.2 hs.2.2.1, hs.2.2.2⟩, hs.2.2.1,
        humin a hs.1, humin b hs.2.1⟩
    refine ⟨hcert.1, fun N hN => ?_⟩
    have huvN : s(u, v) ∈ N :=
      bridge_mem_every_perfectMatching ⟨hcert.1, rfl⟩ huvM hbr hN
    -- Peel `s(u, v)` and apply induction to `M.erase s(u, v)`.
    let M' := M.erase s(u, v)
    let N' := N.erase s(u, v)
    have hM'_cert : IsRankCert G M' r := by
      refine ⟨hcert.1.subset (erase_subset _ _),
        fun a b hab => hcert.2.1 a b (mem_of_mem_erase hab),
        fun a b hab hreach => hcert.2.2 a b (mem_of_mem_erase hab) ?_⟩
      exact hreach.mono Set.Subset.rfl (satVerts_mono (erase_subset _ _)) le_rfl
    have hN'_pm : IsPerfectMatchingOn G (satVerts M') N' := by
      refine ⟨hN.1.subset (erase_subset _ _), ?_⟩
      rw [hN.1.satVerts_erase huvN, hN.2, hcert.1.satVerts_erase huvM]
    have hlt : M'.card < k := by rw [← hcard]; exact card_erase_lt_of_mem huvM
    have heq' : N.erase s(u, v) = M.erase s(u, v) := (ih M'.card hlt M' rfl hM'_cert).2 N' hN'_pm
    rw [← insert_erase huvN, ← insert_erase huvM, heq']

/-- Necessity: every uniquely restricted matching has a nonnegative bottleneck rank
certificate (via Kotzig's bridge theorem). -/
theorem exists_rankCert_of_isUniquelyRestricted {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hurm : IsUniquelyRestricted G M) : ∃ r : V → ℚ, (∀ v, 0 ≤ r v) ∧ IsRankCert G M r := by
  suffices h : ∀ k : ℕ, ∀ M : Finset (Sym2 V), M.card = k →
      IsUniquelyRestricted G M → ∃ r : V → ℚ, (∀ v, 0 ≤ r v) ∧ IsRankCert G M r from
    h M.card M rfl hurm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M hcard hurm
    by_cases hM : M = ∅
    · subst hM
      exact ⟨fun _ => 0, fun _ => le_rfl, IsMatching.empty G, by simp, by simp⟩
    have hMne : M.Nonempty := nonempty_iff_ne_empty.2 hM
    have hSne : (satVerts M).Nonempty := by
      obtain ⟨e, he⟩ := hMne
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, mem_satVerts.2 ⟨s(u, v), he, by simp⟩⟩
    obtain ⟨e, heM, hbr⟩ := kotzig_bridge ⟨hurm.1, rfl⟩ hurm.2 hSne
    induction e using Sym2.ind with
    | _ u v =>
      let M' := M.erase s(u, v)
      have hM'_urm : IsUniquelyRestricted G M' := hurm.subset (erase_subset _ _)
      have hlt : M'.card < k := by rw [← hcard]; exact card_erase_lt_of_mem heM
      obtain ⟨r', hr'0, hcert'⟩ := ih M'.card hlt M' rfl hM'_urm
      let r : V → ℚ := fun w => if w = u ∨ w = v then 0 else r' w + 1
      have hr0 : ∀ w, 0 ≤ r w := fun w => by
        dsimp only [r]; split_ifs
        · exact le_rfl
        · have := hr'0 w; linarith
      refine ⟨r, hr0, hurm.1, ?_, ?_⟩
      · intro a b hab
        by_cases h1 : s(a, b) = s(u, v)
        · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r]
        · have hau : a ≠ u := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 u (eq ▸ Sym2.mem_mk_left a b) (by simp)
          have hav : a ≠ v := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 v (eq ▸ Sym2.mem_mk_left a b) (by simp)
          have hbu : b ≠ u := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 u (eq ▸ Sym2.mem_mk_right a b) (by simp)
          have hbv : b ≠ v := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 v (eq ▸ Sym2.mem_mk_right a b) (by simp)
          simp only [r, hau, hav, hbu, hbv, or_self, ↓reduceIte]
          rw [hcert'.2.1 a b (mem_erase.2 ⟨h1, hab⟩)]
      · intro a b hab hreach
        by_cases h1 : s(a, b) = s(u, v)
        · -- Bridge edge `s(u, v)`: any `ReachAt` step is a `SubStep`, contradicting `hbr`.
          have hsub : ReflTransGen (SubStep G (satVerts M) s(a, b)) a b :=
            ReflTransGen.mono (fun x y hs => ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.1.2⟩) _ _ hreach
          exact (isBridgeIn_pair.1 (h1 ▸ hbr)).2.2.2 hsub
        · -- Remaining edge `s(a, b) ∈ M'`: `r a = r' a + 1 ≥ 1 > 0`, so `u, v` cannot be used.
          have hau : a ≠ u := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 u (eq ▸ Sym2.mem_mk_left a b) (by simp)
          have hav : a ≠ v := fun eq =>
            hurm.1.2 s(a, b) hab s(u, v) heM h1 v (eq ▸ Sym2.mem_mk_left a b) (by simp)
          have hra : r a = r' a + 1 := by simp [r, hau, hav]
          have hra_pos : 0 < r a := by rw [hra]; have := hr'0 a; linarith
          apply hcert'.2.2 a b (mem_erase.2 ⟨h1, hab⟩)
          refine ReflTransGen.mono (fun x y hs => ?_) _ _ hreach
          have hxuv : ¬ (x = u ∨ x = v) := fun h => by
            have hrx : r x = 0 := by simp [r, h]
            linarith [hs.2.2.2.2.1]
          have hyuv : ¬ (y = u ∨ y = v) := fun h => by
            have hry : r y = 0 := by simp [r, h]
            linarith [hs.2.2.2.2.2]
          have hxM' : x ∈ satVerts M' := by
            rw [hurm.1.satVerts_erase heM]
            exact mem_erase.2 ⟨fun h => hxuv (Or.inr h),
              mem_erase.2 ⟨fun h => hxuv (Or.inl h), hs.1⟩⟩
          have hyM' : y ∈ satVerts M' := by
            rw [hurm.1.satVerts_erase heM]
            exact mem_erase.2 ⟨fun h => hyuv (Or.inr h),
              mem_erase.2 ⟨fun h => hyuv (Or.inl h), hs.2.1⟩⟩
          have hrx' : r' a ≤ r' x := by
            have hrx : r x = r' x + 1 := by simp [r, hxuv]
            linarith [hs.2.2.2.2.1]
          have hry' : r' a ≤ r' y := by
            have hry : r y = r' y + 1 := by simp [r, hyuv]
            linarith [hs.2.2.2.2.2]
          exact ⟨hxM', hyM', hs.2.2.1, hs.2.2.2.1, hrx', hry'⟩

/-- **Global Bottleneck Certificate Theorem**: a matching `M` of `G` is uniquely restricted if
and only if it has a rational bottleneck bridge-peeling certificate `r : V → ℚ`. -/
theorem exists_rankCert_iff_isUniquelyRestricted {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    IsUniquelyRestricted G M ↔ ∃ r : V → ℚ, IsRankCert G M r :=
  ⟨fun h => let ⟨r, _, hc⟩ := exists_rankCert_of_isUniquelyRestricted h; ⟨r, hc⟩,
   fun ⟨_, hc⟩ => isUniquelyRestricted_of_rankCert hc⟩

end Equivalence

end URMTreewidth
