import URMGraphPaths
import URMTransition

namespace URMForestLift.Reduction.Graph
open URMTreewidth Piece

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {r : V → ℚ} {s : Sym2 V → Prop}

def Agrees (M : Finset (Sym2 V)) (r : V → ℚ) :=
  ∀ x y, s(x,y) ∈ M → r x = r y

theorem Agrees.at_ends (h : Agrees M r) {e : Sym2 V} (he : e ∈ M) :
    r (ends e).1 = r (ends e).2 :=
  h _ _ (by rw [pair]; exact he)

theorem saturated {e : Sym2 V} (he : e ∈ M) :
    (ends e).1 ∈ satVerts M ∧ (ends e).2 ∈ satVerts M := by
  have hm : s((ends e).1,(ends e).2) ∈ M := by rw [pair]; exact he
  exact ⟨mem_satVerts.mpr ⟨_,hm,by simp⟩,mem_satVerts.mpr ⟨_,hm,by simp⟩⟩

/-- For any induced subpiece and any tie rule, survival is precisely
the absence of avoiding paths at the matched thresholds. -/
theorem safe_iff {E : Set (Sym2 V)} {A : Finset V} (sub : E ⊆ G.edgeSet)
    (eq : Agrees M r) (run : On ends (data M r).weight (live E A) s) :
    Safe (data M r) (live E A) s ↔
    ∀ e ∈ live E A, e ∈ M →
      ¬ ReachAt G (E \ {e}) A r (r (ends e).1) (ends e).1 (ends e).2 := by
  unfold Safe
  refine (run.survive_iff (data M r).selected).trans ?_
  constructor
  · intro clear e he hm
    exact mt (bypass_iff M r G E A sub hm (eq.at_ends hm)).mpr
      (clear e he ((chosen M r e).mpr hm))
  · intro clear e he hsel
    have hm := (chosen M r e).mp hsel
    exact mt (bypass_iff M r G E A sub hm (eq.at_ends hm)).mp (clear e he hm)

theorem root_safe_iff (h : IsMatching G M) (eq : Agrees M r)
    (run : On ends (data M r).weight (live G.edgeSet (satVerts M)) s) :
    Safe (data M r) (live G.edgeSet (satVerts M)) s ↔ IsRankCert G M r := by
  rw [safe_iff (Set.Subset.refl G.edgeSet) eq run]
  constructor
  · intro clear
    refine ⟨h,eq,?_⟩
    intro x y hm path
    refine clear s(x,y) ⟨h.1 _ hm,saturated hm⟩ hm ?_
    rcases orientation x y with ⟨u,v⟩|⟨u,v⟩
    · rw [← u,← v]; exact path
    · rw [← u,← v,← eq x y hm]; exact ReachAt.symm path
  · intro cert e _ he
    have hp : s((ends e).1,(ends e).2) ∈ M := by rw [pair]; exact he
    simpa only [pair] using cert.2.2 _ _ hp

/-- The reference accepts exactly when some full run on the active
induced graph retains all matched edges. -/
def Pass (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ) :=
  ∃ s, On ends (data M r).weight (live G.edgeSet (satVerts M)) s ∧
    Safe (data M r) (live G.edgeSet (satVerts M)) s

theorem pass_iff (h : IsMatching G M) (eq : Agrees M r) :
    Pass G M r ↔ IsRankCert G M r := by
  constructor
  · rintro ⟨_,run,safe⟩
    exact (root_safe_iff h eq run).mp safe
  · intro cert
    obtain ⟨s,run⟩ := finite_run ends (data M r).weight (live G.edgeSet (satVerts M))
    exact ⟨s,run,(root_safe_iff h eq run).mpr cert⟩

theorem unique_iff (h : IsMatching G M) :
    IsUniquelyRestricted G M ↔ ∃ r, Agrees M r ∧ Pass G M r := by
  rw [exists_rankCert_iff_isUniquelyRestricted]
  constructor
  · rintro ⟨r,cert⟩
    exact ⟨r,cert.2.1,(pass_iff h cert.2.1).mpr cert⟩
  · rintro ⟨r,eq,ok⟩
    exact ⟨r,(pass_iff h eq).mp ok⟩

end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.Agrees.at_ends
#print axioms URMForestLift.Reduction.Graph.saturated
#print axioms URMForestLift.Reduction.Graph.safe_iff
#print axioms URMForestLift.Reduction.Graph.root_safe_iff
#print axioms URMForestLift.Reduction.Graph.pass_iff
#print axioms URMForestLift.Reduction.Graph.unique_iff
