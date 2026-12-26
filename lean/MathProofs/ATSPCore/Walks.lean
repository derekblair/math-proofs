import MathProofs.ATSPCore.Search
import Mathlib.Tactic.Push

/-! A retained set may contain no forbidden pair and no directed walk
of L+1 mandatory steps. Repeated vertices are allowed in the walk. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V : Type}

def starts (E : V → V → Prop) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | k+1 =>
    let R := starts E S k
    S.filter (fun u => ∃ v ∈ R, E u v)

section
variable {E G : V → V → Prop} {S : Finset V} {k : ℕ} {u : V}

lemma starts_mono (h : ∀ a ∈ S, ∀ b ∈ S, E a b → G a b) (k : ℕ) :
    starts E S k ⊆ starts G S k := by
  have sub (n : ℕ) : starts E S n ⊆ S := by
    cases n with
    | zero => exact Subset.rfl
    | succ => exact filter_subset _ _
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    intro x hx
    obtain ⟨hs,y,hy,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,y,ih hy,h x hs y (sub k hy) he⟩

/-- Select one predecessor at each step of the dynamic program. -/
def trace (E : V → V → Prop) (S : Finset V) :
    (k : ℕ) → (u : V) → u ∈ starts E S k → Finset V
  | 0, u, _ => {u}
  | k+1, u, hu =>
    let h : ∃ v ∈ starts E S k, E u v := (mem_filter.mp hu).2
    insert u (trace E S k h.choose h.choose_spec.1)

lemma trace_spec (hu : u ∈ starts E S k) :
    let B := trace E S k u hu
    B.Nonempty ∧ B ⊆ S ∧ B.card ≤ k+1 ∧
      ∀ U : Finset V, B ⊆ U → u ∈ starts E U k := by
  induction k generalizing u with
  | zero =>
    change u ∈ S at hu
    simp [trace,hu,starts]
  | succ k ih =>
    have hs : u ∈ S := (mem_filter.mp hu).1
    have he : ∃ v ∈ starts E S k, E u v := (mem_filter.mp hu).2
    let v := he.choose
    have hv : v ∈ starts E S k := he.choose_spec.1
    let B := trace E S k v hv
    obtain ⟨_,sub,card,keep⟩ := ih hv
    change (insert u B).Nonempty ∧ insert u B ⊆ S ∧ (insert u B).card ≤ k+1+1 ∧
      ∀ U : Finset V, insert u B ⊆ U → u ∈ starts E U (k+1)
    refine ⟨insert_nonempty ..,insert_subset hs sub,(card_insert_le ..).trans
      (Nat.succ_le_succ card),?_⟩
    intro U h
    obtain ⟨hu',hb⟩ := insert_subset_iff.mp h
    exact mem_filter.mpr ⟨hu',v,keep U hb,he.choose_spec.2⟩

end

variable (H E : V → V → Prop) (L : ℕ)

def Clean (S : Finset V) :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ H u v) ∧ starts E S (L+1) = ∅

def obstruction (S : Finset V) :=
  if pair : ∃ u ∈ S, ∃ v ∈ S, H u v then
    {pair.choose,pair.choose_spec.2.choose}
  else if walk : (starts E S (L+1)).Nonempty then
    trace E S (L+1) walk.choose walk.choose_spec
  else ∅

theorem obstruct (S : Finset V) :
    let B := obstruction H E L S
    B ⊆ S ∧ B.card ≤ L+2 ∧ (B = ∅ ↔ Clean H E L S) ∧
      (B ≠ ∅ → ∀ U : Finset V, U ⊆ S → Clean H E L U → ∃ v ∈ B, v ∉ U) := by
  have avoid (B : Finset V) (sub : B ⊆ S) (hb : B.Nonempty) (hc : B.card ≤ L+2)
      (conflict : ∀ U, B ⊆ U → ¬ Clean H E L U) :
      B ⊆ S ∧ B.card ≤ L+2 ∧ (B = ∅ ↔ Clean H E L S) ∧
        (B ≠ ∅ → ∀ U : Finset V, U ⊆ S → Clean H E L U → ∃ v ∈ B, v ∉ U) := by
    refine ⟨sub,hc,iff_of_false hb.ne_empty (conflict S sub),?_⟩
    intro _ U _ hg
    by_contra! no
    exact conflict U (fun x hx => no x hx) hg
  dsimp only
  unfold obstruction
  split
  next hp =>
    let u := hp.choose
    let v := hp.choose_spec.2.choose
    have hu : u ∈ S := hp.choose_spec.1
    have hv : v ∈ S := hp.choose_spec.2.choose_spec.1
    apply avoid {u,v} (insert_subset hu (singleton_subset_iff.mpr hv)) (insert_nonempty ..)
    · exact (card_insert_le ..).trans (by simp)
    intro U h hc
    exact hc.1 u (h (by simp)) v (h (by simp)) hp.choose_spec.2.choose_spec.2
  next hp =>
    split
    next hw =>
      obtain ⟨a,b,c,d⟩ := trace_spec hw.choose_spec
      apply avoid _ b a c
      intro U h hg
      have := d U h
      rw [hg.2] at this
      simp at this
    next hw =>
      push Not at hp
      simp [Clean,not_nonempty_iff_eq_empty.mp hw]
      exact hp

theorem clean_spec : Obstructions (Clean H E L) (obstruction H E L) where
  detect S := (obstruct H E L S).2.2.1
  inside S := (obstruct H E L S).1
  hit S := (obstruct H E L S).2.2.2

theorem search_size (m : ℕ) (S : Finset V) :
    nodes (obstruction H E L) m S ≤ (m+1) * (L+2)^m :=
  node_bound _ (by omega) (fun T => (obstruct H E L T).2.1) _ _

end ATSPCore
