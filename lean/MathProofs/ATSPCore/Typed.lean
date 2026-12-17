import MathProofs.ATSPCore.Search
import Mathlib.Tactic.Linarith

/-! One-sided typed cores. On a retained set every off-diagonal price is a
row potential plus a column table chosen by the row's type. For a fixed type
map this holds exactly when no rectangle and no directed triangle within one
type is violated. Deleting a label of such a violation gives a search with at
most four branches per node. -/
noncomputable section
namespace ATSPCore.Typed
open Finset
open scoped Classical

variable {V T : Type} (r : V → T) (w : V → V → ℤ)

/-- Off-diagonal prices on `U` are a row potential plus a column table
indexed by the type of the row. -/
def OneSided (U : Finset V) : Prop :=
  ∃ (f : V → ℤ) (K : T → V → ℤ), ∀ u ∈ U, ∀ v ∈ U, u ≠ v → w u v = f u + K (r u) v

/-- A violated rectangle: two rows of one type, two further columns, four
distinct labels and unequal crossed sums. -/
def Rect (u u' v v' : V) : Prop :=
  r u = r u' ∧ u ≠ u' ∧ u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' ∧ v ≠ v' ∧
    w u v + w u' v' ≠ w u v' + w u' v

/-- A violated triangle: three distinct labels of one type whose two
directed triangles have different prices. -/
def Tri (x y z : V) : Prop :=
  r x = r y ∧ r x = r z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    w x y + w y z + w z x ≠ w x z + w z y + w y x

/-- No violated rectangle or triangle has all its labels in `U`. -/
def Clear (U : Finset V) : Prop :=
  (∀ u ∈ U, ∀ u' ∈ U, ∀ v ∈ U, ∀ v' ∈ U, ¬ Rect r w u u' v v') ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ¬ Tri r w x y z

variable {r w}

/-- The empty set is clear. -/
lemma clear_empty : Clear r w ∅ :=
  ⟨fun u hu => absurd hu (notMem_empty u),fun x hx => absurd hx (notMem_empty x)⟩

/-- Subsets of a clear set are clear. -/
lemma clear_mono {S U : Finset V} (h : Clear r w S) (sub : U ⊆ S) : Clear r w U :=
  ⟨fun u hu u' hu' v hv v' hv' hr =>
    h.1 u (sub hu) u' (sub hu') v (sub hv) v' (sub hv') hr,
    fun x hx y hy z hz ht => h.2 x (sub hx) y (sub hy) z (sub hz) ht⟩

theorem clear_of_oneSided {U : Finset V} (h : OneSided r w U) : Clear r w U := by
  obtain ⟨f,K,hf⟩ := h
  constructor
  · rintro u hu u' hu' v hv v' hv' ⟨e,_,n2,n3,n4,n5,_,ne⟩
    apply ne
    rw [hf u hu v hv n2,hf u' hu' v' hv' n5,hf u hu v' hv' n3,hf u' hu' v hv n4,e]
    ring
  · rintro x hx y hy z hz ⟨e1,e2,n1,n2,n3,ne⟩
    apply ne
    rw [hf x hx y hy n1,hf y hy z hz n3,hf z hz x hx (Ne.symm n2),hf x hx z hz n2,
      hf z hz y hy (Ne.symm n3),hf y hy x hx (Ne.symm n1),← e1,← e2]
    ring

/-- Rows `R` of one type with columns `U`: the rectangle and triangle
identities give a row potential and a column table. The reference row `ρ`
fixes the table off its own column, any third label fixes the shift of
another row, and a second row fixes the table at `ρ`. -/
lemma single {R U : Finset V} (hR : R ⊆ U)
    (rect : ∀ u ∈ R, ∀ u' ∈ R, ∀ v ∈ U, ∀ v' ∈ U, u ≠ u' → u ≠ v → u ≠ v' → u' ≠ v →
      u' ≠ v' → v ≠ v' → w u v + w u' v' = w u v' + w u' v)
    (tri : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z →
      w x y + w y z + w z x = w x z + w z y + w y x) :
    ∃ f K : V → ℤ, ∀ u ∈ R, ∀ v ∈ U, u ≠ v → w u v = f u + K v := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨ρ,hρ⟩
  · exact ⟨0,0,by simp⟩
  let c (u : V) : V := if h : ∃ c ∈ U, c ≠ u ∧ c ≠ ρ then h.choose else ρ
  let f (u : V) : ℤ := if u = ρ then 0 else w u (c u) - w ρ (c u)
  have shift (u : V) (hu : u ∈ R) (ne : u ≠ ρ) (x : V) (hx : x ∈ U) (xu : x ≠ u) (xρ : x ≠ ρ) :
      f u = w u x - w ρ x := by
    have ex : ∃ c ∈ U, c ≠ u ∧ c ≠ ρ := ⟨x,hx,xu,xρ⟩
    have hc : c u = ex.choose := dite_eq_left ex
    obtain ⟨cu,cnu,cnρ⟩ := ex.choose_spec
    simp only [f,ite_eq_right ne,hc]
    by_cases e : x = ex.choose
    · rw [e]
    have := rect u hu ρ hρ x hx ex.choose cu ne (Ne.symm xu) (Ne.symm cnu) (Ne.symm xρ)
      (Ne.symm cnρ) e
    linarith
  let σ : V := if h : ∃ s ∈ R, s ≠ ρ then h.choose else ρ
  refine ⟨f,fun v => if v = ρ then w σ ρ - f σ else w ρ v,?_⟩
  intro u hu v hv uv
  by_cases uρ : u = ρ
  · subst uρ
    simp [f,Ne.symm uv]
  by_cases vρ : v = ρ
  · subst vρ
    simp only [ite_true]
    have ex : ∃ s ∈ R, s ≠ v := ⟨u,hu,uρ⟩
    have hs : σ = ex.choose := dite_eq_left ex
    obtain ⟨sR,sne⟩ := ex.choose_spec
    rw [hs]
    by_cases su : ex.choose = u
    · rw [su]; ring
    rw [shift u hu uρ ex.choose (hR sR) su sne,
      shift ex.choose sR sne u (hR hu) (Ne.symm su) uρ]
    have := tri u hu ex.choose sR v hρ (Ne.symm su) uρ sne
    linarith
  show w u v = f u + (if v = ρ then w σ ρ - f σ else w ρ v)
  rw [ite_eq_right vρ,shift u hu uρ v hv (Ne.symm uv) vρ]
  ring

theorem oneSided_of_clear {U : Finset V} (h : Clear r w U) : OneSided r w U := by
  have part (t : T) : ∃ f K : V → ℤ, ∀ u ∈ U.filter (r · = t), ∀ v ∈ U, u ≠ v →
      w u v = f u + K v := by
    apply single (filter_subset _ _)
    · intro u hu u' hu' v hv v' hv' n1 n2 n3 n4 n5 n6
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hu',eu'⟩ := mem_filter.mp hu'
      by_contra ne
      exact h.1 u hu u' hu' v hv v' hv' ⟨eu.trans eu'.symm,n1,n2,n3,n4,n5,n6,ne⟩
    · intro x hx y hy z hz n1 n2 n3
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      by_contra ne
      exact h.2 x hx y hy z hz ⟨ex.trans ey.symm,ex.trans ez.symm,n1,n2,n3,ne⟩
  choose f K hfK using part
  exact ⟨fun u => f (r u) u,K,fun u hu v hv ne => hfK (r u) u (mem_filter.mpr ⟨hu,rfl⟩) v hv ne⟩

/-- The rectangle and triangle identities characterize one-sided typed cores. -/
theorem oneSided_iff {U : Finset V} : OneSided r w U ↔ Clear r w U :=
  ⟨clear_of_oneSided,oneSided_of_clear⟩

/-- Only the types of retained rows matter. -/
lemma oneSided_congr {r' : V → T} {U : Finset V} (h : ∀ u ∈ U, r u = r' u) :
    OneSided r w U ↔ OneSided r' w U := by
  constructor
  · rintro ⟨f,K,hf⟩
    exact ⟨f,K,fun u hu v hv ne => (h u hu) ▸ hf u hu v hv ne⟩
  · rintro ⟨f,K,hf⟩
    exact ⟨f,K,fun u hu v hv ne => (h u hu).symm ▸ hf u hu v hv ne⟩

lemma oneSided_mono {U U' : Finset V} (sub : U' ⊆ U) (h : OneSided r w U) :
    OneSided r w U' := by
  obtain ⟨f,K,hf⟩ := h
  exact ⟨f,K,fun u hu v hv ne => hf u (sub hu) v (sub hv) ne⟩

variable (r w)

/-- The label set of a violated rectangle or triangle. -/
def Witness (O : Finset V) : Prop :=
  (∃ u u' v v', O = {u,u',v,v'} ∧ Rect r w u u' v v') ∨
    ∃ x y z, O = {x,y,z} ∧ Tri r w x y z

/-- Some violation inside `S`, or the empty set. -/
def violation (S : Finset V) : Finset V :=
  if h : ∃ O ⊆ S, Witness r w O then h.choose else ∅

variable {r w}

lemma witness_card {O : Finset V} (h : Witness r w O) : O.card ≤ 4 := by
  rcases h with ⟨u,u',v,v',rfl,_⟩ | ⟨x,y,z,rfl,_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by simp)))

lemma witness_nonempty {O : Finset V} (h : Witness r w O) : O.Nonempty := by
  rcases h with ⟨u,u',v,v',rfl,_⟩ | ⟨x,y,z,rfl,_⟩ <;> exact insert_nonempty ..

lemma clear_iff {S : Finset V} : Clear r w S ↔ ¬ ∃ O ⊆ S, Witness r w O := by
  constructor
  · rintro h ⟨O,sub,(⟨u,u',v,v',rfl,hr⟩ | ⟨x,y,z,rfl,ht⟩)⟩
    · exact h.1 u (sub (by simp)) u' (sub (by simp)) v (sub (by simp)) v' (sub (by simp)) hr
    · exact h.2 x (sub (by simp)) y (sub (by simp)) z (sub (by simp)) ht
  · intro h
    constructor
    · intro u hu u' hu' v hv v' hv' hr
      refine h ⟨{u,u',v,v'},?_,.inl ⟨u,u',v,v',rfl,hr⟩⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · intro x hx y hy z hz ht
      refine h ⟨{x,y,z},?_,.inr ⟨x,y,z,rfl,ht⟩⟩
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption

lemma violation_card (S : Finset V) : (violation r w S).card ≤ 4 := by
  unfold violation
  split
  next h => exact witness_card h.choose_spec.2
  · simp

/-- Violations are obstructions for one-sided typed cores of a fixed map. -/
theorem violation_spec : Obstructions (OneSided r w) (violation r w) where
  detect S := by
    rw [oneSided_iff,clear_iff]
    unfold violation
    split
    next h => exact iff_of_false (witness_nonempty h.choose_spec.2).ne_empty (not_not.mpr h)
    next h => exact iff_of_true rfl h
  inside S := by
    unfold violation
    split
    next h => exact h.choose_spec.1
    · exact empty_subset _
  hit S hb U sub good := by
    unfold violation at hb ⊢
    by_cases h : ∃ O ⊆ S, Witness r w O
    · rw [dite_eq_left h]
      by_contra hn
      refine (clear_iff.mp (clear_of_oneSided good)) ⟨h.choose,fun x hx => ?_,h.choose_spec.2⟩
      by_contra hx'
      exact hn ⟨x,hx,hx'⟩
    · rw [dite_eq_right h] at hb
      exact absurd rfl hb

variable [Fintype V] (r w)

/-- Fixed-map recognition: delete one label of a violation per level. -/
def recognize (m : ℕ) : Option (Finset V) := search (violation r w) m univ

theorem failure {m : ℕ} :
    recognize r w m = none ↔ ¬ ∃ U, ATSPCore.Fits (OneSided r w) univ m U :=
  rejected violation_spec

theorem success {m : ℕ} {U : Finset V} (he : recognize r w m = some U) :
    Fintype.card V ≤ U.card + m ∧ OneSided r w U := by
  obtain ⟨_,hc,hg⟩ := found violation_spec he
  exact ⟨by simpa using hc,hg⟩

/-- At most `(m+1) 4^m` recursive calls, counting every sibling. -/
theorem fixed_nodes (m : ℕ) : nodes (violation r w) m univ ≤ (m+1) * 4^m :=
  node_bound _ (by norm_num) violation_card m _

end ATSPCore.Typed
