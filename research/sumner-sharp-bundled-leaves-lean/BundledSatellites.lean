import TwoSatellites
import Mathlib.Combinatorics.Hall.Basic

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem inScore_union {A B : Finset V} (h : Disjoint A B) (v : V) :
    inScore a (A ∪ B) v = inScore a A v + inScore a B v := by
  have eq : (A ∪ B).filter (fun u => a u v) =
      (A.filter (fun u => a u v)) ∪ (B.filter (fun u => a u v)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  unfold inScore
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hu hv =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1

theorem cross_flip (X Y : Finset V) :
    (∑ y ∈ Y, inScore (fun u v => a v u) X y) = ∑ x ∈ X, inScore a Y x := by
  simp only [inScore, Finset.card_filter]
  exact Finset.sum_comm

theorem disjoint_scores_partition (ha : IsTournament a) {H : Finset V} {v : V}
    (h : v ∉ H) :
    inScore a H v + inScore (fun u w => a w u) H v = H.card := by
  have eq : H.filter (fun u => a v u) = H.filter (fun u => ¬ a u v) := by
    ext u
    simp only [Finset.mem_filter]
    exact and_congr_right fun hu => ha.orient (fun e => h (e.symm ▸ hu))
  unfold inScore
  rw [eq]
  exact Finset.card_filter_add_card_filter_not _

theorem cross_bad_budget [Fintype V] (ha : IsTournament a) {H U : Finset V}
    {d δ : ℕ} (hd : 0 < d) (hδ : 0 < δ) (hH : H.card + δ = 2*d)
    (hdj : Disjoint H U)
    (hl : ∀ x ∈ H, inScore a Finset.univ x ≤ d-1)
    (hb : ∀ v ∈ U, d ≤ inScore (fun x y => a y x) H v) :
    U.card ≤ δ-1 ∧ (δ ≠ 1 → U.card < δ-1) := by
  have hdef (x : V) (hx : x ∈ H) :
      inScore a H x + inScore a U x ≤ d-1 := by
    rw [← inScore_union a hdj]
    exact (inScore_mono a (Finset.subset_univ _) x).trans (hl x hx)
  have hsum : (∑ x ∈ H, inScore a H x) + (∑ x ∈ H, inScore a U x) ≤ H.card*(d-1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _x ∈ H, (d-1) := Finset.sum_le_sum hdef
      _ = _ := by simp
  have hcore := twice_scoreSum a ha H
  have hcross : U.card*d ≤ ∑ x ∈ H, inScore a U x := by
    rw [← cross_flip a H U]
    calc
      _ = ∑ _v ∈ U, d := by simp
      _ ≤ _ := Finset.sum_le_sum hb
  have hm : 2 * (H.card * (d-1)) = H.card * (2*d-2) := by
    rw [show 2*(H.card*(d-1)) = H.card*(2*(d-1)) by ring,
      Nat.mul_sub_left_distrib 2, Nat.mul_one]
  have hhzero : H.card ≠ 0 ∨ U.card = 0 := by
    by_cases h : H.card = 0
    · right
      have hEH := Finset.card_eq_zero.mp h
      have heb : U.card*d ≤ 0 := by simpa [hEH] using hcross
      by_contra hh
      exact (Nat.not_lt_of_ge heb) (Nat.mul_pos (by omega) hd)
    · exact Or.inl h
  rcases hhzero with hh|hh
  · have hassoc : H.card-1+(δ-1) = 2*d-2 := by omega
    have he : H.card*(H.card-1) + H.card*(δ-1) = H.card*(2*d-2) := by
      rw [← Nat.mul_add, hassoc]
    have hineq : (2*d)*U.card ≤ H.card*(δ-1) := by
      rw [show (2*d)*U.card = 2*(U.card*d) by ring]
      omega
    constructor
    · have hle : H.card*(δ-1) ≤ (2*d)*(δ-1) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left (hineq.trans hle) (by omega)
    · intro hδ'
      have hlt : H.card*(δ-1) < (2*d)*(δ-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hineq hlt)
  · omega

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem satellite_pools [Fintype V] (ha : IsTournament a) {d r s : ℕ}
    (hs : 0 < s) (hr : s ≤ r) (hd : 2*s-1 ≤ d)
    (hm : 2*d+2*r+s-1 ≤ Fintype.card V) :
    (∃ p : V, d ≤ inScore a Finset.univ p ∧
      r+s ≤ inScore (fun u v => a v u) Finset.univ p) ∨
    (∃ (p : V) (H S : Finset V), Disjoint H S ∧ p ∉ H ∧
      d+s ≤ inScore a Finset.univ p ∧ r ≤ S.card ∧
      (∀ v ∈ S, a p v ∧ s ≤ inScore a H v)) := by
  classical
  let P (v : V) := d ≤ inScore a Finset.univ v
  let H := Finset.univ.filter fun v => ¬ P v
  let L := Finset.univ.filter P
  let B (p : V) := L.filter fun v => a p v
  have hHo (v : V) (hv : v ∈ H) : inScore a Finset.univ v ≤ d-1 := by
    have hg : ¬ d ≤ inScore a Finset.univ v := (Finset.mem_filter.mp hv).2
    omega
  have hH := card_le_of_scores_le a ha H (d-1) (fun v hv =>
    (inScore_mono a (Finset.subset_univ H) v).trans (hHo v hv))
  have hSum : L.card + H.card = Fintype.card V := by
    simpa only [L, H, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P)
  have hDis : Disjoint H L :=
    Finset.disjoint_left.mpr fun _ hv hv' => (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  by_cases h : ∃ p ∈ L, r+s ≤ (B p).card
  · obtain ⟨p,hp,hBp⟩ := h
    exact Or.inl ⟨p,(Finset.mem_filter.mp hp).2,
      hBp.trans (inScore_mono (fun u v => a v u) (Finset.subset_univ L) p)⟩
  · push Not at h
    have hB (p : V) (hp : p ∈ L) : inScore (fun u v => a v u) L p ≤ r+s-1 := by
      have hg := h p hp
      change (B p).card < r+s at hg
      change (B p).card ≤ _
      omega
    have hL := card_le_of_scores_le (fun u v => a v u) (ha.reverse a) L (r+s-1) hB
    let δ := 2*d - H.card
    have hδ : 0 < δ := by dsimp [δ]; omega
    have hδs : δ ≤ s := by dsimp [δ]; omega
    have hδH : H.card + δ = 2*d := by dsimp [δ]; omega
    have hL' : 2*r+s-1+δ ≤ L.card := by omega
    let Good (v : V) := s ≤ inScore a H v ∧ d+s ≤ inScore a H v + (r+δ-1)
    let G := L.filter Good
    let U := L.filter fun v => ¬ Good v
    have Usub : U ⊆ L := fun _ hv => (Finset.mem_filter.mp hv).1
    have Gsub : G ⊆ L := fun _ hv => (Finset.mem_filter.mp hv).1
    have hunion : G.card + U.card = L.card :=
      Finset.card_filter_add_card_filter_not Good
    have hwrong (v : V) (hv : v ∈ U) : d ≤ inScore (fun x y => a y x) H v := by
      obtain ⟨hvl,hBad⟩ := Finset.mem_filter.mp hv
      have hvH : v ∉ H := fun hvh => Finset.disjoint_left.mp hDis hvh hvl
      have hpart := disjoint_scores_partition a ha hvH
      change ¬ (s ≤ inScore a H v ∧ d+s ≤ inScore a H v +(r+δ-1)) at hBad
      omega
    have hdjU : Disjoint H U := Finset.disjoint_left.mpr fun _ hv hv' =>
      Finset.disjoint_left.mp hDis hv (Usub hv')
    have hU := cross_bad_budget a ha (show 0 < d by omega) hδ hδH hdjU hHo hwrong
    have gCard : 2*r ≤ G.card := by omega
    obtain ⟨p,hp,hpS⟩ := exists_high_score (fun x y => a y x) (ha.reverse a)
      (S:=G) (k:=r) (by omega) gCard
    let S := G.filter fun v => a p v
    have hpL := Gsub hp
    have hpH : p ∉ H := fun he => Finset.disjoint_left.mp hDis he hpL
    have hpIn := in_out_scores a ha L p hpL
    have hpOut := hB p hpL
    have hpIn' : r+δ-1 ≤ inScore a L p := by omega
    have hpG := (Finset.mem_filter.mp hp).2
    change s ≤ inScore a H p ∧ d+s ≤ inScore a H p + (r+δ-1) at hpG
    have hpHL := inScore_mono a (Finset.subset_univ (H ∪ L)) p
    rw [inScore_union a hDis] at hpHL
    refine Or.inr ⟨p,H,S,?_,hpH,by omega,hpS,?_⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hv'
      exact Finset.disjoint_left.mp hDis hv (Gsub (Finset.mem_filter.mp hv').1)
    · intro v hv
      obtain ⟨hvG,hev⟩ := Finset.mem_filter.mp hv
      have hg := (Finset.mem_filter.mp hvG).2
      exact ⟨hev,hg.1⟩

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem inward_block (ha : IsTournament a) (S : Finset V) (n : ℕ)
    (h₀ : 0 < S.card) (hc : 2*n ≤ S.card) :
    ∃ f : Option (Fin n) ↪ V, (∀ u, f u ∈ S) ∧ ∀ j, a (f (some j)) (f none) := by
  have h : ∃ q ∈ S, n ≤ inScore a S q := by
    by_cases hn : 0 < n
    · exact exists_high_score a ha hn hc
    · obtain ⟨q,hq⟩ := Finset.card_pos.mp h₀
      exact ⟨q,hq,by omega⟩
  obtain ⟨q,hq,hq'⟩ := h
  let I := S.filter fun u => a u q
  obtain ⟨x⟩ : Nonempty (Fin n ↪ I) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hq'
  have hax (j : Fin n) : a (x j).1 q := (Finset.mem_filter.mp (x j).2).2
  have nqx (j : Fin n) : (x j).1 ≠ q :=
    fun e => ha.loopless q (e ▸ hax j)
  let f : Option (Fin n) → V
    | none => q
    | some j => (x j).1
  have hf : Function.Injective f := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => exact False.elim (nqx j h.symm)
    | some i =>
      cases v with
      | none => exact False.elim (nqx i h)
      | some j => exact congrArg some (x.injective (Subtype.ext h))
  refine ⟨⟨f,hf⟩,?_,hax⟩
  intro u
  cases u with
  | none => exact hq
  | some j => exact (Finset.mem_filter.mp (x j).2).1

abbrev BundleSlot {ι : Type*} (m : ι → ℕ) := Σ i : ι, Option (Fin (m i))

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem bundled_forest_of_capacity (ha : IsTournament a) {ι : Type*} [DecidableEq ι]
    (defaultV : V) (m : ι → ℕ) (D : Finset ι) (S : Finset V)
    (h₁ : D.card + (∑ i ∈ D, m i) ≤ S.card)
    (h₂ : 2 * (∑ i ∈ D, m i) ≤ S.card) :
    ∃ f : BundleSlot m → V, (∀ t, t.1 ∈ D → f t ∈ S) ∧
      Set.InjOn f {t | t.1 ∈ D} ∧
      (∀ i ∈ D, ∀ j : Fin (m i), a (f ⟨i,some j⟩) (f ⟨i,none⟩)) := by
  induction D using Finset.strongInductionOn generalizing S with
  | _ D ih =>
    by_cases he : D = ∅
    · subst D
      refine ⟨fun _ => defaultV, ?_, ?_, ?_⟩
      · simp
      · intro x hx
        exact False.elim (Finset.notMem_empty _ hx)
      · simp
    have hDc : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hex : ∃ i ∈ D, (0 < m i) ∨ (∑ j ∈ D, m j) = 0 := by
      by_cases hh : ∃ i ∈ D, 0 < m i
      · obtain ⟨i,hi,hhi⟩ := hh
        exact ⟨i,hi,Or.inl hhi⟩
      · push Not at hh
        obtain ⟨i,hi⟩ := Finset.card_pos.mp hDc
        refine ⟨i,hi,Or.inr ?_⟩
        apply Finset.sum_eq_zero
        intro j hj
        have h := hh j hj
        omega
    obtain ⟨i,hi,hm⟩ := hex
    have hsm : (∑ j ∈ D.erase i, m j) + m i = ∑ j ∈ D, m j :=
      Finset.sum_erase_add D m hi
    obtain ⟨g,hg,ag⟩ := inward_block a ha S (m i) (by omega) (by omega)
    let T := Finset.univ.image g
    have hTS : T ⊆ S := by
      intro v hv
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
      exact hg t
    have hTc : T.card = m i + 1 := by
      rw [Finset.card_image_of_injective _ g.injective]
      simp
    have hdiff := Finset.card_sdiff_add_card_eq_card hTS
    have hDc' := Finset.card_erase_of_mem hi
    obtain ⟨f,hf,hfi,af⟩ := ih (D.erase i) (Finset.erase_ssubset hi) (S \ T)
      (by omega) (by rcases hm with hh|hh <;> omega)
    let F (t : BundleSlot m) :=
      Function.update (β := fun i => Option (Fin (m i)) → V)
        (fun j u => f ⟨j,u⟩) i g t.1 t.2
    have eSame (u : Option (Fin (m i))) : F ⟨i,u⟩ = g u := by simp [F]
    have eDiff (t : BundleSlot m) (hne : t.1 ≠ i) : F t = f t := by
      rcases t with ⟨j,u⟩
      simp [F, Function.update_of_ne hne]
    have hgT (u : Option (Fin (m i))) : g u ∈ T := Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
    refine ⟨F,?_,?_,?_⟩
    · rintro ⟨j,u⟩ hj
      by_cases e : j = i
      · subst j
        rw [eSame]
        exact hg u
      · rw [eDiff _ e]
        exact (Finset.mem_sdiff.mp (hf _ (Finset.mem_erase.mpr ⟨e,hj⟩))).1
    · rintro ⟨j,u⟩ hj ⟨k,v⟩ hk ee
      change j ∈ D at hj
      change k ∈ D at hk
      by_cases e : j = i <;> by_cases e' : k = i
      · subst j; subst k
        rw [eSame,eSame] at ee
        exact congrArg (Sigma.mk i) (g.injective ee)
      · subst j
        rw [eSame,eDiff _ e'] at ee
        exact False.elim ((Finset.mem_sdiff.mp (hf _ (Finset.mem_erase.mpr ⟨e',hk⟩))).2
          (ee ▸ hgT u))
      · subst k
        rw [eDiff _ e,eSame] at ee
        exact False.elim ((Finset.mem_sdiff.mp (hf _ (Finset.mem_erase.mpr ⟨e,hj⟩))).2
          (ee.symm ▸ hgT v))
      · rw [eDiff _ e,eDiff _ e'] at ee
        exact hfi (Finset.mem_erase.mpr ⟨e,hj⟩) (Finset.mem_erase.mpr ⟨e',hk⟩) ee
    · intro j hj u
      by_cases e : j = i
      · subst j
        rw [eSame,eSame]
        exact ag u
      · rw [eDiff _ e,eDiff _ e]
        exact af j (Finset.mem_erase.mpr ⟨e,hj⟩) u

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem fill_large_pools {ι : Type*} [Fintype ι] (T : ι → Finset V)
    (h : ∀ i, Fintype.card ι ≤ (T i).card) :
    ∃ f : ι ↪ V, ∀ i, f i ∈ T i := by
  classical
  have hh (S : Finset ι) : S.card ≤ (S.biUnion T).card := by
    by_cases he : S = ∅
    · simp [he]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact S.card_le_univ.trans ((h i).trans (Finset.card_le_card fun _ hv =>
        Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))
  obtain ⟨f,hf,hf'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  exact ⟨⟨f,hf⟩,hf'⟩

theorem of_disjoint_bundles {ι : Type*} (m : ι → ℕ) (c : ι ↪ V)
    (x : (Σ i : ι, Fin (m i)) ↪ V)
    (hn : ∀ i j, c i ≠ x j) :
    ∃ f : BundleSlot m ↪ V,
      (∀ i, f ⟨i,none⟩ = c i) ∧ ∀ i j, f ⟨i,some j⟩ = x ⟨i,j⟩ := by
  let f : BundleSlot m → V
    | ⟨i,none⟩ => c i
    | ⟨i,some j⟩ => x ⟨i,j⟩
  have hf : Function.Injective f := by
    rintro ⟨i,(_|j)⟩ ⟨i',(_|j')⟩ h
    · have e := c.injective (show c i = c i' from h)
      subst i'
      rfl
    · exact False.elim (hn i ⟨i',j'⟩ h)
    · exact False.elim (hn i' ⟨i,j⟩ h.symm)
    · have e := x.injective (show x ⟨i,j⟩ = x ⟨i',j'⟩ from h)
      exact congrArg (fun t : Σ i : ι, Fin (m i) => (⟨t.1,some t.2⟩ : BundleSlot m)) e
  exact ⟨⟨f,hf⟩,fun _ => rfl,fun _ _ => rfl⟩

theorem root_assemble {ι : Type*} (m : ι → ℕ) (p : V) {d : ℕ}
    (l : Fin d ↪ V) (f : BundleSlot m ↪ V)
    (hLp : ∀ i, l i ≠ p) (hFp : ∀ j, f j ≠ p)
    (hLF : ∀ i j, l i ≠ f j) :
    ∃ g : Option (Fin d ⊕ BundleSlot m) ↪ V,
      g none = p ∧ (∀ i, g (some (.inl i)) = l i) ∧
      (∀ j, g (some (.inr j)) = f j) := by
  let g : Option (Fin d ⊕ BundleSlot m) → V
    | none => p
    | some (.inl i) => l i
    | some (.inr j) => f j
  have hg : Function.Injective g := by
    rintro (_ | (i|j)) (_ | (i'|j')) e
    · rfl
    · exact False.elim (hLp i' e.symm)
    · exact False.elim (hFp j' e.symm)
    · exact False.elim (hLp i e)
    · exact congrArg (fun i => some (Sum.inl i)) (l.injective e)
    · exact False.elim (hLF i j' e)
    · exact False.elim (hFp j e)
    · exact False.elim (hLF i' j e.symm)
    · exact congrArg (fun j => some (Sum.inr j)) (f.injective e)
  exact ⟨⟨g,hg⟩,rfl,fun _ => rfl,fun _ => rfl⟩

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

abbrev BundledSatelliteVertex {ι : Type*} (d : ℕ) (m : ι → ℕ) :=
  Option (Fin d ⊕ BundleSlot m)

def BundledSatelliteArc {ι : Type*} {d : ℕ} (m : ι → ℕ) :
    BundledSatelliteVertex d m → BundledSatelliteVertex d m → Prop
  | some (.inl _), none => True
  | none, some (.inr ⟨_,none⟩) => True
  | some (.inr ⟨i,some _⟩), some (.inr ⟨j,none⟩) => i = j
  | _, _ => False

theorem bundled_allocate [Fintype V] (ha : IsTournament a)
    {ι : Type*} [Fintype ι] (m : ι → ℕ) {d r s : ℕ}
    (hr : Fintype.card ι = r) (hs : (∑ i, m i) = s) (hrs : s ≤ r)
    (hpools :
      (∃ p : V, d ≤ inScore a Finset.univ p ∧
        r+s ≤ inScore (fun u v => a v u) Finset.univ p) ∨
      (∃ (p : V) (H S : Finset V), Disjoint H S ∧ p ∉ H ∧
        d+s ≤ inScore a Finset.univ p ∧ r ≤ S.card ∧
        (∀ v ∈ S, a p v ∧ s ≤ inScore a H v))) :
    ∃ (p : V) (I : Finset V) (f : BundleSlot m ↪ V),
      d ≤ I.card ∧ (∀ v ∈ I, a v p) ∧ (∀ t, f t ≠ p) ∧
      (∀ t, f t ∉ I) ∧
      (∀ i, a p (f ⟨i,none⟩)) ∧
      (∀ i j, a (f ⟨i,some j⟩) (f ⟨i,none⟩)) := by
  classical
  rcases hpools with ⟨p,hpI,hpO⟩|⟨p,H,S,hDis,hpH,hpI,hS,hS'⟩
  · let I := Finset.univ.filter fun v => a v p
    let O := Finset.univ.filter fun v => a p v
    change d ≤ I.card at hpI
    change r+s ≤ O.card at hpO
    obtain ⟨f,hf,hfi,hfArc⟩ := bundled_forest_of_capacity a ha p m Finset.univ O
      (by rw [Finset.card_univ,hr,hs]; omega) (by rw [hs]; omega)
    have hfi' : Function.Injective f := fun _ _ e =>
      hfi (Finset.mem_univ _) (Finset.mem_univ _) e
    have hf' (t : BundleSlot m) : a p (f t) := (Finset.mem_filter.mp (hf _ (Finset.mem_univ _))).2
    refine ⟨p,I,⟨f,hfi'⟩,hpI,?_,?_,?_,?_,?_⟩
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro t e
      exact ha.loopless p (e ▸ hf' t)
    · intro t ht
      exact IsTournament.noReverse a ha (hf' t) (Finset.mem_filter.mp ht).2
    · intro i
      exact hf' ⟨i,none⟩
    · intro i j
      exact hfArc i (Finset.mem_univ _) j
  · obtain ⟨c'⟩ : Nonempty (ι ↪ S) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe,hr]
      exact hS
    let c : ι ↪ V := c'.trans ⟨Subtype.val,Subtype.val_injective⟩
    have mc (i : ι) : c i ∈ S := (c' i).2
    let A (t : Σ i : ι, Fin (m i)) := H.filter (fun v => a v (c t.1))
    have cardSat : Fintype.card (Σ i : ι, Fin (m i)) = s := by
      rw [Fintype.card_sigma,← hs]
      simp
    obtain ⟨x,hx⟩ := fill_large_pools A (by
      intro t
      rw [cardSat]
      exact (hS' _ (mc t.1)).2)
    have mx (t : Σ i : ι, Fin (m i)) : x t ∈ H := (Finset.mem_filter.mp (hx t)).1
    have ax (t : Σ i : ι, Fin (m i)) : a (x t) (c t.1) := (Finset.mem_filter.mp (hx t)).2
    obtain ⟨f,hfc,hfx⟩ := of_disjoint_bundles m c x (by
      intro i t e
      exact Finset.disjoint_left.mp hDis (e.symm ▸ mx t) (mc i))
    let U := Finset.univ.image x
    let I₀ := Finset.univ.filter fun v => a v p
    let I := I₀ \ U
    have hU : U.card = s := by
      rw [Finset.card_image_of_injective _ x.injective,Finset.card_univ,cardSat]
    have hI : d ≤ I.card := by
      have hle : (U ∩ I₀).card ≤ U.card := Finset.card_le_card (fun _ h =>
        (Finset.mem_inter.mp h).1)
      change d+s ≤ I₀.card at hpI
      dsimp [I]
      rw [Finset.card_sdiff]
      omega
    have hpred {v : V} (h : v ∈ I) : a v p :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    refine ⟨p,I,f,hI,fun _ hv => hpred hv,?_,?_,?_,?_⟩
    · rintro ⟨i,(_|j)⟩
      · rw [hfc]
        intro e
        exact ha.loopless p (e ▸ (hS' _ (mc i)).1)
      · rw [hfx]
        intro e
        exact hpH (e ▸ mx ⟨i,j⟩)
    · rintro ⟨i,(_|j)⟩
      · rw [hfc]
        intro e
        exact IsTournament.noReverse a ha (hS' _ (mc i)).1 (hpred e)
      · rw [hfx]
        intro e
        exact (Finset.mem_sdiff.mp e).2 (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩)
    · intro i
      rw [hfc]
      exact (hS' _ (mc i)).1
    · intro i j
      rw [hfx,hfc]
      exact ax ⟨i,j⟩

theorem bundled_satellites_of_pools [Fintype V] (ha : IsTournament a)
    {ι : Type*} [Fintype ι] (m : ι → ℕ) {d r s : ℕ}
    (hr : Fintype.card ι = r) (hs : (∑ i, m i) = s) (hrs : s ≤ r)
    (hpools :
      (∃ p : V, d ≤ inScore a Finset.univ p ∧
        r+s ≤ inScore (fun u v => a v u) Finset.univ p) ∨
      (∃ (p : V) (H S : Finset V), Disjoint H S ∧ p ∉ H ∧
        d+s ≤ inScore a Finset.univ p ∧ r ≤ S.card ∧
        (∀ v ∈ S, a p v ∧ s ≤ inScore a H v))) :
    ∃ f : BundledSatelliteVertex d m ↪ V,
      ∀ {u v}, BundledSatelliteArc m u v → a (f u) (f v) := by
  obtain ⟨p,I,f,hI,hIp,hFp,hFI,hpf,hff⟩ := bundled_allocate a ha m hr hs hrs hpools
  obtain ⟨l'⟩ : Nonempty (Fin d ↪ I) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hI
  let l : Fin d ↪ V := l'.trans ⟨Subtype.val,Subtype.val_injective⟩
  have ml (i : Fin d) : l i ∈ I := (l' i).2
  obtain ⟨g,hg0,hgL,hgB⟩ := root_assemble m p l f
    (fun i e => ha.loopless p (e ▸ hIp _ (ml i))) hFp
    (fun i j e => hFI j (e ▸ ml i))
  refine ⟨g,?_⟩
  intro u v huv
  rcases u with _ | (i | ⟨i,(_|j)⟩) <;>
    rcases v with _ | (i' | ⟨i',(_|j')⟩) <;>
    simp only [BundledSatelliteArc] at huv <;>
    first
    | contradiction
    | rw [hg0,hgB]; exact hpf _
    | rw [hgL,hg0]; exact hIp _ (ml _)
    | subst i'; rw [hgB,hgB]; exact hff _ _

theorem bundled_satellite_card {ι : Type*} [Fintype ι] (d : ℕ) (m : ι → ℕ) :
    Fintype.card (BundledSatelliteVertex d m) = 1+d+Fintype.card ι+∑ i, m i := by
  simp only [BundledSatelliteVertex, BundleSlot, Fintype.card_option, Fintype.card_sum,
    Fintype.card_fin,Fintype.card_sigma]
  rw [Finset.sum_add_distrib]
  simp
  omega

/-- Groups may be empty; the total number of satellites is s. -/
theorem bundled_satellites_two_n_sub_s_sub_three [Fintype V] (ha : IsTournament a)
    {ι : Type*} [Fintype ι] (m : ι → ℕ) {d s : ℕ}
    (hs₀ : 0 < s) (hs : (∑ i, m i) = s) (hr : s ≤ Fintype.card ι)
    (hd : 2*s-1 ≤ d)
    (hm : 2 * Fintype.card (BundledSatelliteVertex d m) - s - 3 ≤ Fintype.card V) :
    ∃ f : BundledSatelliteVertex d m ↪ V,
      ∀ {u v}, BundledSatelliteArc m u v → a (f u) (f v) := by
  rw [bundled_satellite_card,hs] at hm
  exact bundled_satellites_of_pools a ha m rfl hs hr (satellite_pools a ha hs₀ hr hd (by omega))

#print axioms bundled_satellites_two_n_sub_s_sub_three
end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem cross_sum_capacity [Fintype V] (ha : IsTournament a) {H U : Finset V}
    {d δ : ℕ} (hδ : 0 < δ) (hH : H.card + δ = 2*d) (h₀ : 0 < H.card)
    (hdj : Disjoint H U)
    (hl : ∀ x ∈ H, inScore a Finset.univ x ≤ d-1) :
    2 * (∑ v ∈ U, inScore (fun x y => a y x) H v) ≤ H.card*(δ-1) := by
  rw [cross_flip a H U]
  have hdef (x : V) (hx : x ∈ H) :
      inScore a H x + inScore a U x ≤ d-1 := by
    rw [← inScore_union a hdj]
    exact (inScore_mono a (Finset.subset_univ _) x).trans (hl x hx)
  have hsum : (∑ x ∈ H, inScore a H x) + (∑ x ∈ H, inScore a U x) ≤ H.card*(d-1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _x ∈ H, (d-1) := Finset.sum_le_sum hdef
      _ = _ := by simp
  have hcore := twice_scoreSum a ha H
  have hm : 2 * (H.card * (d-1)) = H.card * (2*d-2) := by
    rw [show 2*(H.card*(d-1)) = H.card*(2*(d-1)) by ring,
      Nat.mul_sub_left_distrib 2, Nat.mul_one]
  have hassoc : H.card-1+(δ-1) = 2*d-2 := by omega
  have he : H.card*(H.card-1) + H.card*(δ-1) = H.card*(2*d-2) := by
    rw [← Nat.mul_add, hassoc]
  omega

theorem cross_half_bad_budget [Fintype V] (ha : IsTournament a) {H U : Finset V}
    {d δ : ℕ} (hδ : 0 < δ) (hH : H.card + δ = 2*d) (h₀ : 0 < H.card)
    (hdj : Disjoint H U)
    (hl : ∀ x ∈ H, inScore a Finset.univ x ≤ d-1)
    (hb : ∀ v ∈ U, if δ = 1 then 0 < inScore (fun x y => a y x) H v
      else H.card ≤ 2 * inScore (fun x y => a y x) H v) :
    U.card ≤ δ-1 := by
  have hcap := cross_sum_capacity a ha hδ hH h₀ hdj hl
  by_cases hd1 : δ=1
  · by_contra! h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have hh := hb v hv
    simp only [ite_eq_left hd1] at hh
    have le : inScore (fun x y => a y x) H v ≤ ∑ w ∈ U, inScore (fun x y => a y x) H w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    have hm : H.card * (δ-1) = 0 := by simp [hd1]
    omega
  · have hsum : H.card * U.card ≤ 2 * (∑ v ∈ U, inScore (fun x y => a y x) H v) := by
      calc
        _ = ∑ _v ∈ U, H.card := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ U, 2 * inScore (fun x y => a y x) H v := by
          apply Finset.sum_le_sum
          intro v hv
          simpa only [ite_eq_right hd1] using hb v hv
        _ = _ := by rw [Finset.mul_sum]
    exact Nat.le_of_mul_le_mul_left (hsum.trans hcap) h₀

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem sharp_satellite_pools [Fintype V] (ha : IsTournament a) {d r s : ℕ}
    (hs : 0 < s) (hr : 2*s-1 ≤ r) (hd : 2*s-1 ≤ d) (hd₀ : 2 ≤ d)
    (hm : 2*d+2*r-1 ≤ Fintype.card V) :
    (∃ p : V, d ≤ inScore a Finset.univ p ∧
      r+s ≤ inScore (fun u v => a v u) Finset.univ p) ∨
    (∃ (p : V) (H S : Finset V), Disjoint H S ∧ p ∉ H ∧
      d+s ≤ inScore a Finset.univ p ∧ r ≤ S.card ∧
      (∀ v ∈ S, a p v ∧ s ≤ inScore a H v)) := by
  classical
  let P (v : V) := d ≤ inScore a Finset.univ v
  let H := Finset.univ.filter fun v => ¬ P v
  let L := Finset.univ.filter P
  let B (p : V) := L.filter fun v => a p v
  have hHo (v : V) (hv : v ∈ H) : inScore a Finset.univ v ≤ d-1 := by
    have hg : ¬ d ≤ inScore a Finset.univ v := (Finset.mem_filter.mp hv).2
    omega
  have hH := card_le_of_scores_le a ha H (d-1) (fun v hv =>
    (inScore_mono a (Finset.subset_univ H) v).trans (hHo v hv))
  have hSum : L.card + H.card = Fintype.card V := by
    simpa only [L, H, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P)
  have hDis : Disjoint H L :=
    Finset.disjoint_left.mpr fun _ hv hv' => (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  by_cases h : ∃ p ∈ L, r+s ≤ (B p).card
  · obtain ⟨p,hp,hBp⟩ := h
    exact Or.inl ⟨p,(Finset.mem_filter.mp hp).2,
      hBp.trans (inScore_mono (fun u v => a v u) (Finset.subset_univ L) p)⟩
  · push Not at h
    have hB (p : V) (hp : p ∈ L) : inScore (fun u v => a v u) L p ≤ r+s-1 := by
      have hg := h p hp
      change (B p).card < r+s at hg
      change (B p).card ≤ _
      omega
    have hL := card_le_of_scores_le (fun u v => a v u) (ha.reverse a) L (r+s-1) hB
    let δ := 2*d - H.card
    have hδ : 0 < δ := by dsimp [δ]; omega
    have hδs : δ ≤ 2*s := by dsimp [δ]; omega
    have hδH : H.card + δ = 2*d := by dsimp [δ]; omega
    have h₀ : 0 < H.card := by omega
    have hL' : (2*r-1)+δ ≤ L.card := by omega
    let Good (v : V) := s ≤ inScore a H v ∧ d+s ≤ inScore a H v + (r+δ-s-1)
    let G := L.filter Good
    let U := L.filter fun v => ¬ Good v
    have Usub : U ⊆ L := fun _ hv => (Finset.mem_filter.mp hv).1
    have Gsub : G ⊆ L := fun _ hv => (Finset.mem_filter.mp hv).1
    have hunion : G.card + U.card = L.card :=
      Finset.card_filter_add_card_filter_not Good
    have hwrong (v : V) (hv : v ∈ U) : if δ = 1 then 0 < inScore (fun x y => a y x) H v
        else H.card ≤ 2 * inScore (fun x y => a y x) H v := by
      obtain ⟨hvl,hBad⟩ := Finset.mem_filter.mp hv
      have hvH : v ∉ H := fun hvh => Finset.disjoint_left.mp hDis hvh hvl
      have hpart := disjoint_scores_partition a ha hvH
      change ¬ (s ≤ inScore a H v ∧ d+s ≤ inScore a H v +(r+δ-s-1)) at hBad
      split <;> omega
    have hdjU : Disjoint H U := Finset.disjoint_left.mpr fun _ hv hv' =>
      Finset.disjoint_left.mp hDis hv (Usub hv')
    have hU := cross_half_bad_budget a ha hδ hδH h₀ hdjU hHo hwrong
    have gCard : 2*r ≤ G.card := by omega
    obtain ⟨p,hp,hpS⟩ := exists_high_score (fun x y => a y x) (ha.reverse a)
      (S:=G) (k:=r) (by omega) gCard
    let S := G.filter fun v => a p v
    have hpL := Gsub hp
    have hpH : p ∉ H := fun he => Finset.disjoint_left.mp hDis he hpL
    have hpIn := in_out_scores a ha L p hpL
    have hpOut := hB p hpL
    have hpIn' : r+δ-s-1 ≤ inScore a L p := by omega
    have hpG := (Finset.mem_filter.mp hp).2
    change s ≤ inScore a H p ∧ d+s ≤ inScore a H p + (r+δ-s-1) at hpG
    have hpHL := inScore_mono a (Finset.subset_univ (H ∪ L)) p
    rw [inScore_union a hDis] at hpHL
    refine Or.inr ⟨p,H,S,?_,hpH,by omega,hpS,?_⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hv'
      exact Finset.disjoint_left.mp hDis hv (Gsub (Finset.mem_filter.mp hv').1)
    · intro v hv
      obtain ⟨hvG,hev⟩ := Finset.mem_filter.mp hv
      have hg := (Finset.mem_filter.mp hvG).2
      exact ⟨hev,hg.1⟩


/-- Sharp host threshold for this parameter range. Compare the analytic lower
obstruction given by the forward join of regular tournaments of orders 2d−1 and 2r−1. -/
theorem bundled_satellites_two_n_sub_two_s_sub_three [Fintype V] (ha : IsTournament a)
    {ι : Type*} [Fintype ι] (m : ι → ℕ) {d s : ℕ}
    (hs₀ : 0 < s) (hs : (∑ i, m i) = s) (hr : 2*s-1 ≤ Fintype.card ι)
    (hd : 2*s-1 ≤ d) (hd₀ : 2 ≤ d)
    (hm : 2 * Fintype.card (BundledSatelliteVertex d m) - 2*s - 3 ≤ Fintype.card V) :
    ∃ f : BundledSatelliteVertex d m ↪ V,
      ∀ {u v}, BundledSatelliteArc m u v → a (f u) (f v) := by
  rw [bundled_satellite_card,hs] at hm
  exact bundled_satellites_of_pools a ha m rfl hs (by omega)
    (sharp_satellite_pools a ha hs₀ hr hd hd₀ (by omega))

#print axioms bundled_satellites_two_n_sub_two_s_sub_three

end HubEmbedding


