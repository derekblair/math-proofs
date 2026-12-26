import LiteralRunCrossings
import CrossingCharge

namespace AcceptingCrossingCharge

open LiteralWordRuns LiteralRunCrossings GlobalGapWords
open scoped BigOperators
variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q]

abbrev Accepted (A : Alphabet → Matrix Q Q ℕ)
    (I F : Finset Q) (w : List Alphabet) :=
  Σ s : ↥I, Σ t : ↥F, ValidStates A w s t

noncomputable instance {A : Alphabet → Matrix Q Q ℕ} {w : List Alphabet} {s t : Q} :
    Fintype (ValidStates A w s t) := by
  classical
  unfold ValidStates
  infer_instance

theorem accepted_card (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (I F : Finset Q) (w : List Alphabet) :
    Fintype.card (Accepted A I F w) = score A I F w := by
  classical
  calc
    Fintype.card (Accepted A I F w) =
        ∑ s : ↥I, ∑ t : ↥F, word A w s t := by
      simp only [Accepted, Fintype.card_sigma, card_validStates A hBool]
    _ = score A I F w := by
      simpa [score, Finset.sum_attach] using
        (Finset.sum_attach I (fun s => ∑ t ∈ F, word A w s t))

/-- Number of bad subsets of d actual disjoint windows, where a bad
subset is crossed by one genuine accepting state sequence. -/
noncomputable def crossed {W : Type*} [DecidableEq W]
    {A : Alphabet → Matrix Q Q ℕ} {I F : Finset Q} {w : List Alphabet}
    (pool : Finset W) (a b : W → Fin (w.length+1)) (p : Accepted A I F w) : Finset W := by
  classical
  exact pool.filter (fun i => ¬ Relation.ReflTransGen (anyLabel A)
     (p.2.2.1 (b i)) (p.2.2.1 (a i)))

theorem literal_bad_charge {W : Type*} [DecidableEq W]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (I F : Finset Q) (w : List Alphabet) (d : ℕ)
    (pool : Finset W) (a b : W → Fin (w.length+1))
    (hforward : ∀ i ∈ pool, a i ≤ b i)
    (hdisj : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    (CrossingCharge.badSets
      (Finset.univ : Finset (Accepted A I F w)) (crossed pool a b) d).card ≤
      score A I F w * (Fintype.card Q - 1).choose d := by
  classical
  have hcap : ∀ p : Accepted A I F w, (crossed pool a b p).card ≤ Fintype.card Q-1 := by
    intro p
    have hb := crossed_windows A w p.1 p.2.1 p.2.2 (crossed pool a b p) a b
      (fun i hi => by
        have h := Finset.mem_filter.mp hi
        exact ⟨hforward i h.1,h.2⟩)
      (fun i hi j hj hne => hdisj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne)
    omega
  have hc := CrossingCharge.card_badSets_le
    (Finset.univ : Finset (Accepted A I F w)) (crossed pool a b) d (Fintype.card Q-1)
    (fun p _ => hcap p)
  simpa [accepted_card A hBool] using hc

#print axioms accepted_card
#print axioms literal_bad_charge
end AcceptingCrossingCharge
