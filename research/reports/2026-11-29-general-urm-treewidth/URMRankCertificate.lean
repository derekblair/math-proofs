import URMCohort
import URMBridgeVerifier
set_option linter.deprecated false

namespace URMRankCertificate
open Relation URMCohort URMBridgeVerifier
variable {V : Type*} [LinearOrder V]
variable {G : V → V → Prop} {m : V → V} {rank : V → ℕ}

def Base (G : V → V → Prop) (m : V → V) (rank : V → ℕ) (r : ℕ) (x y : V) :=
  r ≤ rank x ∧ r ≤ rank y ∧ G x y ∧ ¬ (rank x = r ∧ m x = y)

def Survivor (G : V → V → Prop) (m : V → V) (rank : V → ℕ) (u x y : V) :=
  rank u ≤ rank x ∧ rank u ≤ rank y ∧ Without G u (m u) x y

def Cohorts (m : V → V) (rank : V → ℕ) (C : ℕ → List (V × V)) : Prop :=
  ∀ r, (C r).Nodup ∧ ∀ e, e ∈ C r ↔ rank e.1 = r ∧ m e.1 = e.2 ∧ e.1 < e.2

omit [LinearOrder V] in theorem baseSymm (hG : Symmetric G) (hm : Function.Involutive m)
    (hr : ∀ u, rank (m u) = rank u) (r : ℕ) : Symmetric (Base G m rank r) := by
  intro x y ⟨hx, hy, hg, hn⟩
  refine ⟨hy, hx, hG hg, ?_⟩
  rintro ⟨he, hmy⟩
  have hmx : m x = y := by rw [← hmy, hm]
  exact hn ⟨by rw [← hmy, hr, he], hmx⟩

/-- For the canonically oriented edge of a rank, the cohort-exclusion
graph is exactly the survivor graph with that matching edge removed. -/
theorem exactExcept (hG : Symmetric G) (hm : Function.Involutive m)
    (hneM : ∀ v, m v ≠ v) (hme : ∀ u, G u (m u)) (hr : ∀ u, rank (m u) = rank u)
    {C : ℕ → List (V × V)} (hc : Cohorts m rank C)
    {u : V} (hu : u < m u) (x y : V) :
    Except (Base G m rank (rank u)) (C (rank u)) (u,m u) x y ↔
      Survivor G m rank u x y := by
  constructor
  · rintro (⟨hx, hy, hg, hn⟩ | ⟨⟨a,b⟩, he, hne, ha⟩)
    · refine ⟨hx, hy, hg, ?_⟩
      rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · rw [h1,h2] at hn
        exact hn ⟨rfl,rfl⟩
      · rw [h1,h2] at hn
        exact hn ⟨hr u, hm u⟩
    · obtain ⟨haRank, hab, halt⟩ := ((hc (rank u)).2 (a,b)).mp he
      change rank a = rank u at haRank
      change m a = b at hab
      change a < b at halt
      have hbr : rank b = rank u := by rw [← hab, hr, haRank]
      have hgab : G a b := hab ▸ hme a
      rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨haRank.ge, hbr.ge, hgab, ?_⟩
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact hne rfl
        · exact (not_lt_of_ge hu.le) halt
      · refine ⟨hbr.ge, haRank.ge, hG hgab, ?_⟩
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact (not_lt_of_ge hu.le) halt
        · exact hne rfl
  · rintro ⟨hx, hy, hg, hnot⟩
    by_cases hdel : rank x = rank u ∧ m x = y
    · right
      obtain ⟨hxr, hxy⟩ := hdel
      have hyr : rank y = rank u := by rw [← hxy, hr, hxr]
      have hyx : m y = x := by rw [← hxy, hm]
      have hneq : x ≠ y := fun he => hneM x (hxy.trans he.symm)
      rcases lt_or_gt_of_ne hneq with hl | hl
      · refine ⟨(x,y), ((hc (rank u)).2 _).mpr ⟨hxr,hxy,hl⟩, ?_, Or.inl ⟨rfl,rfl⟩⟩
        intro hh
        exact hnot (Or.inl ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩)
      · refine ⟨(y,x), ((hc (rank u)).2 _).mpr ⟨hyr,hyx,hl⟩, ?_, Or.inr ⟨rfl,rfl⟩⟩
        intro hh
        exact hnot (Or.inr ⟨congrArg Prod.snd hh, congrArg Prod.fst hh⟩)
    · exact Or.inl ⟨hx, hy, hg, hdel⟩

omit [LinearOrder V] in theorem survivorSymm (hG : Symmetric G) (u : V) :
    Symmetric (Survivor G m rank u) := by
  intro x y ⟨hx,hy,hxy,hex⟩
  refine ⟨hy,hx,hG hxy,?_⟩
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · exact hex (Or.inr ⟨h2,h1⟩)
  · exact hex (Or.inl ⟨h2,h1⟩)

omit [LinearOrder V] in theorem reverseSurvivor (hm : Function.Involutive m)
    (hr : ∀ u, rank (m u) = rank u) (u x y : V) :
    Survivor G m rank (m u) x y ↔ Survivor G m rank u x y := by
  simp only [Survivor, hr, Without, hm u]
  rw [or_comm]

theorem certificate_iff (hG : Symmetric G) (hm : Function.Involutive m)
    (hmne : ∀ u, m u ≠ u) (hme : ∀ u, G u (m u)) (hr : ∀ u, rank (m u) = rank u)
    {C : ℕ → List (V × V)} (hc : Cohorts m rank C) :
    (∀ r, Kept (Base G m rank r) (C r)) ↔
      (∀ u, ¬ Conn (Survivor G m rank u) u (m u)) := by
  have main : ∀ u, u < m u → (∀ r, Kept (Base G m rank r) (C r)) →
      ¬ Conn (Survivor G m rank u) u (m u) := by
    intro u hu hk hp
    have hb := (kept_iff_bridges (baseSymm hG hm hr (rank u)) _ (hc (rank u)).1).mp (hk _)
    exact hb (u,m u) (((hc (rank u)).2 _).mpr ⟨rfl,rfl,hu⟩)
      (mono (fun h => (exactExcept hG hm hmne hme hr hc hu _ _).mpr h) hp)
  constructor
  · intro hk u hp
    rcases lt_or_gt_of_ne (Ne.symm (hmne u)) with hu | hu
    · exact main u hu hk hp
    · have hur : m u < m (m u) := by rwa [hm]
      apply main (m u) hur hk
      rw [hm]
      exact mono (fun h => (reverseSurvivor hm hr u _ _).mpr h)
        (symmConn (survivorSymm hG u) hp)
  · intro hs r
    apply (kept_iff_bridges (baseSymm hG hm hr r) _ (hc r).1).mpr
    rintro ⟨u,v⟩ he pp
    obtain ⟨hru, huv, hlt⟩ := ((hc r).2 (u,v)).mp he
    change rank u = r at hru
    change m u = v at huv
    subst r
    subst v
    exact hs u (mono (fun h => (exactExcept hG hm hmne hme hr hc hlt _ _).mp h) pp)

theorem unique_of_incremental_cohorts [Fintype V]
    (hG : Symmetric G) (hm : Function.Involutive m)
    (hmne : ∀ u, m u ≠ u) (hme : ∀ u, G u (m u)) (hr : ∀ u, rank (m u) = rank u)
    {C : ℕ → List (V × V)} (hc : Cohorts m rank C)
    (hk : ∀ r, Kept (Base G m rank r) (C r))
    {n : V → V} (hn : Function.Involutive n)
    (hnne : ∀ v, n v ≠ v) (hne : ∀ v, G v (n v)) : m = n :=
  unique_of_ranked_bridges hm hn hmne hnne hme hne rank
    ((certificate_iff hG hm hmne hme hr hc).mp hk)

#print axioms exactExcept
#print axioms certificate_iff
#print axioms unique_of_incremental_cohorts


noncomputable def canonicalCohort [Fintype V] (m : V → V) (rank : V → ℕ)
    (r : ℕ) : List (V × V) := by
  classical
  exact (Finset.univ.filter fun e : V × V =>
    rank e.1 = r ∧ m e.1 = e.2 ∧ e.1 < e.2).toList

theorem canonicalCohorts [Fintype V] : Cohorts m rank (canonicalCohort m rank) := by
  classical
  intro r
  constructor
  · unfold canonicalCohort
    exact Finset.nodup_toList _
  · intro e
    simp [canonicalCohort]

/-- No supplied enumeration or decomposition is required for verifier
soundness: the finite graph determines the canonical ordered cohorts. -/
theorem unique_of_canonical_incremental [Fintype V]
    (hG : Symmetric G) (hm : Function.Involutive m)
    (hmne : ∀ u, m u ≠ u) (hme : ∀ u, G u (m u)) (hr : ∀ u, rank (m u) = rank u)
    (hk : ∀ r, Kept (Base G m rank r) (canonicalCohort m rank r))
    {n : V → V} (hn : Function.Involutive n)
    (hnne : ∀ v, n v ≠ v) (hne : ∀ v, G v (n v)) : m = n :=
  unique_of_incremental_cohorts hG hm hmne hme hr canonicalCohorts hk hn hnne hne

#print axioms unique_of_canonical_incremental
end URMRankCertificate
