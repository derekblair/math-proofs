import MathProofs.ATSPCore.Walks
import MathProofs.ATSPCore.Relaxation

/-! Recognition with globally supplied factors, including unavailable
entries. Off-core direct prices always come from the original matrix. -/
noncomputable section
namespace ATSPCore.Network
open Finset
open scoped Classical
variable {V I : Type} (N : Network V I) (w : V → V → ℤ)

def high (u v : V) := u ≠ v ∧
  ∃ i, N.emit u i ∧ N.accept i v ∧ N.F u i + N.K i v < w u v

def low (u v : V) := u ≠ v ∧
  ∀ i, N.emit u i → N.accept i v → w u v < N.F u i + N.K i v

def overlay (S : Finset V) (E : V → V → Prop) (D : V → V → ℤ) : Network V I where
  direct u v := u ∉ S ∨ v ∉ S ∨ E u v
  price u v := if u ∈ S ∧ v ∈ S then D u v else w u v
  emit u i := u ∈ S ∧ N.emit u i
  accept i v := v ∈ S ∧ N.accept i v
  F := N.F
  K := N.K

def Admits (L : ℕ) (S : Finset V) :=
  ∃ E D, starts E S (L+1) = ∅ ∧ (N.overlay w S E D).represents w

def canonical (S : Finset V) := N.overlay w S (N.low w) w

variable {L : ℕ} {S : Finset V}

theorem canonical_valid (h : Clean (N.high w) (N.low w) L S) :
    (N.canonical w S).represents w := by
  intro u v hne
  have floor (i : I) (hu : u ∈ S ∧ N.emit u i) (hv : v ∈ S ∧ N.accept i v) :
      w u v ≤ N.F u i + N.K i v :=
    le_of_not_gt fun he => h.1 u hu.1 v hv.1 ⟨hne,i,hu.2,hv.2,he⟩
  constructor
  · by_cases hd : u ∉ S ∨ v ∉ S ∨ N.low w u v
    · exact ⟨none,hd,by simp [canonical,overlay,charge]⟩
    push Not at hd
    have hm : ¬ ∀ i, N.emit u i → N.accept i v → w u v < N.F u i + N.K i v :=
      fun he => hd.2.2 ⟨hne,he⟩
    push Not at hm
    obtain ⟨i,a,b,c⟩ := hm
    exact ⟨some i,⟨⟨hd.1,a⟩,⟨hd.2.1,b⟩⟩,le_antisymm c (floor i ⟨hd.1,a⟩ ⟨hd.2.1,b⟩)⟩
  · rintro (_|i) he
    · simp [canonical,overlay,charge]
    · exact floor i he.1 he.2

theorem admits_iff :
    N.Admits w L S ↔ Clean (N.high w) (N.low w) L S := by
  constructor
  · rintro ⟨E,D,depth,rep⟩
    constructor
    · rintro u hu v hv ⟨hne,i,a,b,c⟩
      exact c.not_ge ((rep u v hne).2 (some i) ⟨⟨hu,a⟩,⟨hv,b⟩⟩)
    · have forced : ∀ u ∈ S, ∀ v ∈ S, N.low w u v → E u v := by
        intro u hu v hv hn
        obtain ⟨j,hj,he⟩ := (rep u v hn.1).1
        cases j with
        | none => simpa [allowed,overlay,hu,hv] using hj
        | some i => exact False.elim ((hn.2 i hj.1.2 hj.2.2).ne he.symm)
      apply Subset.antisymm _ (empty_subset _)
      have sub := starts_mono forced (L+1)
      rw [depth] at sub
      exact sub
  · exact fun h => ⟨N.low w,w,h.2,N.canonical_valid w h⟩

def recognize (L m : ℕ) (S : Finset V) :=
  search (obstruction (N.high w) (N.low w) L) m S

theorem recognition_spec : Obstructions (N.Admits w L) (obstruction (N.high w) (N.low w) L) := by
  rw [show N.Admits w L = Clean (N.high w) (N.low w) L from
    funext fun _ => propext (N.admits_iff w)]
  exact clean_spec ..

theorem failure {m : ℕ} :
    N.recognize w L m S = none ↔ ¬ ∃ U, Fits (N.Admits w L) S m U :=
  rejected (N.recognition_spec w)

theorem success {m : ℕ} {U : Finset V} (he : N.recognize w L m S = some U) :
    U ⊆ S ∧ S.card ≤ U.card + m ∧ starts (N.low w) U (L+1) = ∅ ∧
      (N.canonical w U).represents w := by
  obtain ⟨hs,hc,hg⟩ := found (clean_spec (N.high w) (N.low w) L) he
  exact ⟨hs,hc,hg.2,N.canonical_valid w hg⟩

end ATSPCore.Network
