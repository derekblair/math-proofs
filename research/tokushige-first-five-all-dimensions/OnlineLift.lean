import Std
namespace TokushigeFiveLift
abbrev Triple := Int × Int × Int

def State (s : Triple) : Prop :=
  s.1 + s.2.1 + s.2.2 = 1 ∧
  -4 ≤ s.1 ∧ s.1 ≤ 5 ∧ -4 ≤ s.2.1 ∧ s.2.1 ≤ 5 ∧ -4 ≤ s.2.2 ∧ s.2.2 ≤ 5

def Histogram (b : Int) (h : Triple) : Prop :=
  h.1+h.2.1+h.2.2=b ∧ 0≤h.1 ∧ 0≤h.2.1 ∧ 0≤h.2.2

def Shift (j : Fin 3) (h : Triple) : Triple :=
  if j=0 then h else if j=1 then (h.2.1,h.2.2,h.1) else (h.2.2,h.1,h.2.1)

def reinsert (s h : Triple) (k : Int) : Triple :=
  (s.1+h.1-k,s.2.1+h.2.1-k,s.2.2+h.2.2-k)

theorem reinsert_one (s h : Triple) (k : Int) (hk : k=1 ∨ k=2)
    (hs : State s) (hh : Histogram (3*k) h) :
    ∃ j : Fin 3, State (reinsert s (Shift j h) k) := by
  rcases s with ⟨s₀,s₁,s₂⟩
  rcases h with ⟨h₀,h₁,h₂⟩
  simp only [State, Histogram] at hs hh
  have hb : State (reinsert (s₀,s₁,s₂) (h₀,h₁,h₂) k) ∨
      State (reinsert (s₀,s₁,s₂) (h₁,h₂,h₀) k) ∨
      State (reinsert (s₀,s₁,s₂) (h₂,h₀,h₁) k) := by
    simp only [State, reinsert]
    omega
  rcases hb with h₀|h₁|h₂
  · exact ⟨0,h₀⟩
  · exact ⟨1,h₁⟩
  · exact ⟨2,h₂⟩
def center (h : Triple) (k : Int) : Triple :=
  (h.1-k,h.2.1-k,h.2.2-k)

def addTriple (a b : Triple) : Triple :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

theorem center_add (s h : Triple) (k d : Int) :
    center (addTriple s h) (k+d) = reinsert (center s k) h d := by
  rcases s with ⟨s₀,s₁,s₂⟩
  rcases h with ⟨h₀,h₁,h₂⟩
  simp [center, addTriple, reinsert]
  omega

theorem center_add_balanced (s : Triple) (k d : Int) :
    center (addTriple s (d,d,d)) (k+d) = center s k := by
  rw [center_add]
  rcases s with ⟨s₀,s₁,s₂⟩
  simp [center, reinsert]

theorem reinsert_counts (s h : Triple) (k d : Int)
    (hd : d=1 ∨ d=2) (hs : State (center s k)) (hh : Histogram (3*d) h) :
    ∃ j : Fin 3, State (center (addTriple s (Shift j h)) (k+d)) := by
  obtain ⟨j,hj⟩ := reinsert_one (center s k) h d hd hs hh
  exact ⟨j, by rwa [center_add]⟩

structure Block where
  step : Int
  hist : Triple
  goodStep : step=1 ∨ step=2
  goodHist : Histogram (3*step) hist

/-- The entire chosen rotation path, with the invariant attached to each state. -/
inductive Path : Triple → List Block → Triple → Prop where
  | nil {s} : State s → Path s [] s
  | cons {s b bs z} (j : Fin 3) :
      State s → Path (reinsert s (Shift j b.hist) b.step) bs z → Path s (b::bs) z

theorem path_finish {s z : Triple} {bs : List Block} (hp : Path s bs z) : State z := by
  induction hp with
  | nil hs => exact hs
  | cons _ _ _ ih => exact ih

theorem reinsert_all (bs : List Block) (s : Triple) (hs : State s) :
    ∃ z, Path s bs z ∧ State z := by
  induction bs generalizing s with
  | nil => exact ⟨s, Path.nil hs, hs⟩
  | cons b bs ih =>
    obtain ⟨j,hj⟩ := reinsert_one s b.hist b.step b.goodStep hs b.goodHist
    obtain ⟨z,hz,hgood⟩ := ih _ hj
    exact ⟨z, Path.cons j hs hz, hgood⟩

#print axioms reinsert_one
#print axioms center_add_balanced
#print axioms reinsert_counts
#print axioms reinsert_all
end TokushigeFiveLift
