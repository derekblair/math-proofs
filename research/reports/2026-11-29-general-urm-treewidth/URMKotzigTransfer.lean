import URMRankExistence
import MathProofs.URMTreewidth.Kotzig

namespace URMRankExistence
open URMTreewidth URMCohort URMRankCertificate
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {m : V → V}

/-- Translate uniqueness of the partner function to uniqueness of the
edge set, then apply hereditary uniqueness before invoking Kotzig. -/
theorem kotzig_of_unique (hm : Function.Involutive m) (he : ∀ u, G.Adj u (m u))
    (hu : ∀ n : V → V, Function.Involutive n → (∀ u, G.Adj u (n u)) → m = n) :
    KotzigProperty G.Adj m := by
  classical
  let pairs := fun s : Finset V => s.image (fun u => s(u, m u))
  have sat (s : Finset V) (hc : Closed m s) : satVerts (pairs s) = s := by
    ext x
    rw [mem_satVerts]
    constructor
    · rintro ⟨e,he',hx⟩
      obtain ⟨u,hus,rfl⟩ := Finset.mem_image.mp he'
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hus
      · exact hc _ hus
    · exact fun hx => ⟨s(x,m x), Finset.mem_image.mpr ⟨x,hx,rfl⟩, by simp⟩
  have allSat := sat Finset.univ (fun _ _ => Finset.mem_univ _)
  have incident (x : V) (e : Sym2 V) (h : e ∈ pairs Finset.univ) (hx : x ∈ e) :
      e = s(x,m x) := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rfl
    · rw [hm u, Sym2.eq_swap]
  have urm : IsUniquelyRestricted G (pairs Finset.univ) := by
    constructor
    · constructor
      · intro e h
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
        exact G.mem_edgeSet.mpr (he u)
      · intro a ha b hb ne x hx hy
        exact ne ((incident x a ha hx).trans (incident x b hb hy).symm)
    · intro N hN
      have hn (x : V) := hN.1.exists_partner (v := x) (by rw [hN.2,allSat]; simp)
      choose n hn using hn
      have inv : Function.Involutive n := by
        intro x
        exact hN.1.partner_unique (hn (n x)).1 (by rw [Sym2.eq_swap]; exact (hn x).1)
      have eq := hu n inv (fun x => hN.1.adj (hn x).1)
      have mem (x : V) : s(x,m x) ∈ N := by rw [eq]; exact (hn x).1
      ext e
      constructor
      · intro h
        induction e using Sym2.ind with
        | _ a b =>
          have hab := hN.1.partner_unique h (mem a)
          exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by rw [hab]⟩
      · intro h
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
        exact mem u
  intro s hs hc
  have sub : pairs s ⊆ pairs Finset.univ := Finset.image_mono (fun x => s(x,m x)) (Finset.subset_univ s)
  have us := urm.subset sub
  have eq := sat s hc
  obtain ⟨e,hes,hb⟩ := kotzig_bridge (G := G) (M := pairs s) ⟨us.1,eq⟩
    (fun N h => us.2 N (by rw [eq]; exact h)) hs
  obtain ⟨u,hus,rfl⟩ := Finset.mem_image.mp hes
  refine ⟨u,hus,fun path => (isBridgeIn_pair.mp hb).2.2.2 ?_⟩
  exact URMCohort.mono (fun h => ⟨h.1,h.2.1,h.2.2.1,
    fun heq => h.2.2.2 (Sym2.eq_iff.mp heq)⟩) path

theorem canonical_iff_unique (hm : Function.Involutive m) (he : ∀ u, G.Adj u (m u)) :
    (∃ rank : V → ℕ, (∀ u, rank (m u) = rank u) ∧
      ∀ r, Kept (Base G.Adj m rank r) (canonicalCohort m rank r)) ↔
    ∀ n : V → V, Function.Involutive n → (∀ u, G.Adj u (n u)) → m = n := by
  have hsym : ∀ ⦃x y⦄, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have ne := fun u => (G.ne_of_adj (he u)).symm
  constructor
  · rintro ⟨rank,hr,hk⟩ n hn hen
    exact unique_of_canonical_incremental hsym hm ne he hr hk hn
      (fun u => (G.ne_of_adj (hen u)).symm) hen
  · exact fun hu => canonical_from_kotzig hsym hm ne he (kotzig_of_unique hm he hu)

end URMRankExistence
#print axioms URMRankExistence.kotzig_of_unique
#print axioms URMRankExistence.canonical_iff_unique
