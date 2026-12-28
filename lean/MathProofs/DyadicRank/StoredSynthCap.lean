import MathProofs.DyadicRank.StoredSynthGenerate

/-! When execution supplies a length allowance L, only consider
sizes up to L-2. If the original winner fits, this returns exactly
the same tape and count, even if several words pass at that size. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program)
variable {n p q L : ℕ} {N : Fin n → List (Fin n)}

def cutoff (n p L : ℕ) := min (ceiling n p) (L-2)

def limited (T : Program n p) (L q : ℕ) : Program n p × ℕ :=
  let y := search (samples T q) (cutoff n p L)
  (y.1.getD ⟨0,[]⟩,y.2)

theorem limited_eq [NeZero q] (hl : (generate N p q).1.k+2 ≤ L) :
    limited (baseline N p) L q = generate N p q := by
  let t := table N p q
  obtain ⟨P,he,hv,hk⟩ := won t (ceiling n p) (witness N p)
  have hb : P.k+2 ≤ L := by
    change ((search t (ceiling n p)).1.getD ⟨0,[]⟩).k+2 ≤ L at hl
    rw [he,Option.getD_some] at hl
    exact hl
  have h : P.k ≤ cutoff n p L := le_min hk (by omega)
  obtain ⟨V,hs,_⟩ := won t (cutoff n p L) ⟨P,hv,h⟩
  have ha := stable t hs (show cutoff n p L ≤ ceiling n p from min_le_left _ _)
  exact congrArg (fun y : Trial (Program n p) => (y.1.getD ⟨0,[]⟩,y.2)) ha.symm

end DyadicRank.StoredSynth
