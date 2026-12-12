import C8MatchingFourAtlasCore
import C8GraphPairedStocks

namespace C8Skeleton

open C8MaxMatching Ports Finset
open C8Skeleton.ContactMask

/-- Generic actual-graph assembly. Only the concrete atlas/cap checks are
parameters; the maximum matching, support transport, and unrestricted
large-cap argument occur here. -/
theorem matching_four_bounds_of_charts {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 4 → Bool → V)
    (injective : Function.Injective (fun p : Fin 4 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (charts : List Graph)
    (cert : ∀ i : Fin bank4.length, Certifies charts bank4[i.val]! (missingEdges bank4[i.val]!))
    (checked : ∀ j, j < charts.length → ∀ c : Fin 8 ↪ V,
      (∀ i r : Fin 8, adj charts[j]! i.val r.val = true ↔ G.Adj (c i) (c r)) →
      (∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true))) →
      (∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) →
      6 ≤ Δ → Δ ≤ 10 → H.edgeFinset.card ≤ if Δ=6 then 23 else 7*Δ-21) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ-21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  by_cases high : 11 ≤ Δ
  · have h := edge_count_of_maximum G H 4 Δ e sub cap injective edges maximum
    have hC : (4 : Nat).choose 2 = 6 := by decide +kernel
    rw [hC] at h
    exact ⟨fun _ => by omega, fun h6 => by omega⟩
  let pair (i : Nat) : Fin 4 × Bool :=
    (⟨(i/2)%4,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := e (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 8 := by
    intro i j hi hj h
    have he : pair i = pair j := injective h
    have p := congrArg (fun x : Fin 4 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%4 = (j/2)%4 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<4),Nat.mod_eq_of_lt (by omega : j/2<4)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have same (i : Fin 4) : s (2*i.val) = e i false ∧ s (2*i.val+1) = e i true := by
    have a : 2*i.val/2=i.val := by omega
    have b : (2*i.val+1)/2=i.val := by omega
    have c : (2*i.val)%2=0 := by omega
    have d : (2*i.val+1)%2=1 := by omega
    simp [s,pair,a,b,c,d,Nat.mod_eq_of_lt i.isLt]
  have sp (j : Nat) (hj : j < 4) : H.Adj (s (2*j)) (s (2*j+1)) := by
    obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
    rw [h1,h2]
    exact edges ⟨j,hj⟩
  have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 8 ∧ x = s j := by
    obtain ⟨i,b,rfl⟩ := h
    have il := i.isLt
    cases b
    · exact ⟨2*i.val, by omega, (same i).1.symm⟩
    · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
  have hm := reps_matching injective edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card injective]
    exact maximum N h
  obtain ⟨j,hj,c,amb,pr,range⟩ :=
    normalized_support4_of_certificates G H s charts cert inj sp sub strong free
  have pairH (q : Fin 4) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
    simpa [pairEnd, Bool.toNat] using pr q
  have cover ⦃x y : V⦄ (hxy : H.Adj x y) : x ∈ Set.range c ∨ y ∈ Set.range c := by
    by_contra! no
    have left := (reps_unmatched_iff e x).2 (fun h => no.1 ((range x).2 (one h)))
    have right := (reps_unmatched_iff e y).2 (fun h => no.2 ((range y).2 (one h)))
    exact unmatched_independent hm hmax left right hxy.ne hxy
  constructor
  · intro lo
    simpa only [if_neg (by omega : Δ ≠ 6)] using checked j hj c amb pairH cover (by omega) (by omega)
  · intro six
    simpa only [if_pos six] using checked j hj c amb pairH cover (by omega) (by omega)

#print axioms matching_four_bounds_of_charts
end C8Skeleton
