import URMRankCertificate
set_option linter.deprecated false

namespace URMRankExistence
open Relation URMCohort URMBridgeVerifier URMRankCertificate

variable {V : Type*} [LinearOrder V] {m : V → V} {G : V → V → Prop}

def Closed (m : V → V) (s : Finset V) : Prop := ∀ u ∈ s, m u ∈ s

/-- Named premise, not a formalization of Kotzig's theorem: every nonempty
matching-closed induced graph has an exposed matching bridge. -/
def KotzigProperty (G : V → V → Prop) (m : V → V) : Prop :=
  ∀ s : Finset V, s.Nonempty → Closed m s →
    ∃ u ∈ s, ¬ ReflTransGen (fun x y => x ∈ s ∧ y ∈ s ∧
      Without G u (m u) x y) u (m u)

theorem peel_ranks (hG : Symmetric G) (hm : Function.Involutive m)
    (kotzig : KotzigProperty G m) (s : Finset V) (hs : Closed m s) :
    ∃ rank : V → ℕ,
      (∀ u, 0 < rank u ↔ u ∈ s) ∧
      (∀ u ∈ s, rank (m u) = rank u) ∧
      (∀ u ∈ s, ¬ Conn (Survivor G m rank u) u (m u)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = ∅
    · exact ⟨fun _ => 0, by simp [he]⟩
    obtain ⟨u, hu, hbridge⟩ := kotzig s (Finset.nonempty_iff_ne_empty.mpr he) hs
    let p := m u
    have hp : p ∈ s := hs u hu
    let t := (s.erase u).erase p
    have ht : t ⊂ s := Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset _ _) (Finset.erase_ssubset hu)
    have hts : t ⊆ s := ht.1
    have htc : Closed m t := by
      intro v hv
      obtain ⟨hvp, hvu, hvs⟩ : v ≠ p ∧ v ≠ u ∧ v ∈ s := by
        simpa [t, Finset.mem_erase] using hv
      have hn1 : m v ≠ p := fun h => hvu (hm.injective h)
      have hn2 : m v ≠ u := by
        intro h
        apply hvp
        change v = m u
        rw [← h, hm]
      exact Finset.mem_erase.mpr ⟨hn1, Finset.mem_erase.mpr ⟨hn2, hs v hvs⟩⟩
    obtain ⟨old, hold, holdm, holdb⟩ := ih t ht htc
    let rank := fun v => if v ∈ t then old v + 1 else if v ∈ s then 1 else 0
    have rankT : ∀ v ∈ t, rank v = old v + 1 := by
      intro v hv
      simp [rank, hv]
    have rankS : ∀ v ∈ s, v ∉ t → rank v = 1 := by
      intro v hv hvt
      simp [rank, hv, hvt]
    have spos : ∀ v, 0 < rank v ↔ v ∈ s := by
      intro v
      by_cases hv : v ∈ t
      · simp [rank, hv, hts hv]
      · simp [rank, hv]
        split <;> simp_all
    have hout : ∀ v, v ∉ t → rank v ≤ 1 := by
      intro v hv
      simp [rank, hv]
      split <;> omega
    have hnotu : u ∉ t := by simp [t]
    have hnotp : p ∉ t := by simp [t]
    have hrU : rank u = 1 := rankS u hu hnotu
    have hrP : rank p = 1 := rankS p hp hnotp
    refine ⟨rank, spos, ?_, ?_⟩
    · intro v hv
      by_cases hvt : v ∈ t
      · rw [rankT v hvt, rankT (m v) (htc v hvt), holdm v hvt]
      · have hva : v = u ∨ v = p := by
          by_contra nh
          push Not at nh
          exact hvt (Finset.mem_erase.mpr ⟨nh.2, Finset.mem_erase.mpr ⟨nh.1,hv⟩⟩)
        rcases hva with rfl | rfl
        · exact hrP.trans hrU.symm
        · rw [show m p = u from hm u, hrU, hrP]
    · intro v hv hpath
      by_cases hvt : v ∈ t
      · apply holdb v hvt
        have hrv : rank v = old v + 1 := rankT v hvt
        apply mono (fun {x y} h => ?_) hpath
        obtain ⟨hx, hy, hxy⟩ := h
        have hvp : 0 < old v := (hold v).mpr hvt
        have hxt : x ∈ t := by
          by_contra hh
          have hh' := hout x hh
          omega
        have hyt : y ∈ t := by
          by_contra hh
          have hh' := hout y hh
          omega
        rw [hrv, rankT x hxt] at hx
        rw [hrv, rankT y hyt] at hy
        exact ⟨by omega, by omega, hxy⟩
      · have hva : v = u ∨ v = p := by
          by_contra nh
          push Not at nh
          exact hvt (Finset.mem_erase.mpr ⟨nh.2, Finset.mem_erase.mpr ⟨nh.1,hv⟩⟩)
        rcases hva with rfl | rfl
        · apply hbridge
          exact mono (fun h => ⟨(spos _).mp (by have := h.1; omega),
            (spos _).mp (by have := h.2.1; omega), h.2.2⟩) hpath
        · apply hbridge
          have hp' := symmConn (survivorSymm hG p) hpath
          rw [show m p = u from hm u] at hp'
          apply mono (fun {x y} h => ?_) hp'
          obtain ⟨hx, hy, hxy⟩ := h
          have hw : Without G u p x y := by
            simpa only [p, hm u, Without, or_comm] using hxy
          exact ⟨(spos _).mp (by omega), (spos _).mp (by omega), hw⟩

#print axioms peel_ranks

theorem canonical_from_kotzig [Fintype V] (hG : Symmetric G)
    (hm : Function.Involutive m) (hmne : ∀ u, m u ≠ u)
    (hme : ∀ u, G u (m u)) (kotzig : KotzigProperty G m) :
    ∃ rank : V → ℕ, (∀ u, rank (m u) = rank u) ∧
      ∀ r, Kept (Base G m rank r) (canonicalCohort m rank r) := by
  obtain ⟨rank, _, heq, hbridge⟩ := peel_ranks hG hm kotzig Finset.univ
    (fun _ _ => Finset.mem_univ _)
  have he : ∀ u, rank (m u) = rank u := fun u => heq u (Finset.mem_univ u)
  exact ⟨rank, he, (certificate_iff hG hm hmne hme he canonicalCohorts).mpr
    (fun u => hbridge u (Finset.mem_univ u))⟩

#print axioms canonical_from_kotzig
end URMRankExistence
