import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.DegreeBounds
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Search

/-!
# Splitting the remaining Table 1 searches by maximum degree

The two encodings both enforce the lower degree bound and independence of high
vertices. This suffices to apply the rooted searches directly to each model.
On orders through 40 the large-degree part is closed. The version with the
extra degree cap has a refutation exactly when the original search does.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.TableOne

open SimpleGraph Gate

variable {n : ℕ}

/-- The cutoff is strict. Every vertex has fewer than `degreeCutoff n` neighbours. -/
def below (n : ℕ) : Formula n :=
  every fun v => .neg (.ge n (degreeCutoff n) (edge v))

private theorem value_below {τ : Bit n → Bool} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : Represents τ G) :
    value τ (below n) = true ↔ ∀ v, G.degree v < degreeCutoff n := by
  simp only [below, value_every, value_neg, value_degree h, Nat.not_le]

/-- This step needs no minimality or lexicographic assumptions on the graph. -/
theorem below_of_avoids {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : n ≤ 40) (hD : CondD G) (hR : CondR1 G) (hno : AvoidsRealizableDyadicCycles G) :
    ∀ v, G.degree v < degreeCutoff n := by
  intro v
  let _ : Nonempty (Fin n) := ⟨v⟩
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  have hmax (w : Fin n) : G.degree w ≤ G.degree r := (G.degree_le_maxDegree w).trans_eq hr
  by_contra! h
  have hd := h.trans (hmax v)
  have hh : 4 ≤ G.degree r := by
    unfold degreeCutoff at hd
    split_ifs at hd <;> omega
  apply (avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle G).mp hno
  refine (covered_of_le_40 hn).cycle hD r hd hmax ?_ (Fintype.card_fin n).le
  intro w hw
  have hlt : ¬4 ≤ G.degree w := fun h4 =>
    hR r (mem_highVerts.mpr hh) w (mem_highVerts.mpr h4) ((G.mem_neighborFinset _ _).mp hw)
  have := hD w
  omega

/-- A new CNF assignment is chosen after adding the gate. Only the graph projection
and the two semantic tests must stay fixed. -/
private theorem split_degree {g : Formula n}
    {P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop}
    (hn : n ≤ 40)
    (hv : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (τ : Bit n → Bool),
      Represents τ G → (value τ g = true ↔ P G))
    (hDR : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], P G → CondD G ∧ CondR1 G) :
    Refutation (both g (.neg (below n))) ∧
      (Refutation (both g (below n)) ↔ Refutation g) := by
  have hlow (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
      Models (both g (below n)) G ↔ P G ∧ ∀ v, G.degree v < degreeCutoff n := by
    apply models_iff
    intro τ h
    rw [value_both, hv G τ h, value_below h]
  have hhigh (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
      Models (both g (.neg (below n))) G ↔ P G ∧ ¬∀ v, G.degree v < degreeCutoff n := by
    apply models_iff
    intro τ h
    rw [value_both, hv G τ h, value_neg, value_below h]
  have hm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Models g G ↔ P G :=
    models_iff (hv G)
  simp only [Refutation, closed_iff_noModel]
  refine ⟨?_, ?_, ?_⟩
  · intro σ hc G _ he _ hno
    obtain ⟨hp,habove⟩ := (hhigh G).mp ⟨σ,he,hc⟩
    exact habove (below_of_avoids hn (hDR G hp).1 (hDR G hp).2 hno)
  · intro hz σ hc G _ he hlex hno
    have hp := (hm G).mp ⟨σ,he,hc⟩
    obtain ⟨ρ,hr,hc'⟩ := (hlow G).mpr ⟨hp,below_of_avoids hn (hDR G hp).1 (hDR G hp).2 hno⟩
    exact hz ρ hc' G hr hlex hno
  · intro hz σ hc G _ he hlex hno
    obtain ⟨ρ,hr,hc'⟩ := (hm G).mpr ((hlow G).mp ⟨σ,he,hc⟩).1
    exact hz ρ hc' G hr hlex hno

theorem split_e1 (hn : n ≤ 40) :
    Refutation (both (e1 n) (.neg (below n))) ∧
      (Refutation (both (e1 n) (below n)) ↔ Refutation (e1 n)) :=
  split_degree (P := fun G _ => SatE1 G) hn (fun _ _ _ h => value_e1 h)
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩)

theorem split_e2 (hl : 3 ≤ n) (hn : n ≤ 40) :
    Refutation (both (e2 n) (.neg (below n))) ∧
      (Refutation (both (e2 n) (below n)) ↔ Refutation (e2 n)) :=
  split_degree (P := fun G _ => SatE2 G) hn (fun _ _ _ h => value_e2 h hl)
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.TableOne
