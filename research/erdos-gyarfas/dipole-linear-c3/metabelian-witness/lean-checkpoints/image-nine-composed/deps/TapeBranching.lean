prelude
import Init.Classical
import Init.ByCases
import Init.RCases
import Init.Data.List.Lemmas
import Init.Data.Fin.Lemmas
import Init.Omega
import Init.WF

namespace MetabelianTape

/-- A simple cycle with a power-of-two length at least four. -/
def ExistsDyadicCycle {V : Type} (Adj : V → V → Prop) : Prop :=
  ∃ k : Nat, ∃ p : Fin (2 ^ (k + 2)) → V,
    (∀ i j, p i = p j → i = j) ∧
    ∀ i : Fin (2 ^ (k + 2)),
      Adj (p i) (p ⟨(i.val + 1) % (2 ^ (k + 2)),
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def TrueRows {R : Type} (holds : R → Prop) (rows : List R) : Prop :=
  ∀ r, r ∈ rows → holds r

theorem TrueRows.push {R : Type} {holds : R → Prop} {rows : List R}
    {row : R} (h : TrueRows holds rows) (hr : holds row) :
    TrueRows holds (row :: rows) := by
  intro x hx
  rcases List.mem_cons.mp hx with hx | hx
  · simpa only [hx] using hr
  · exact h x hx

/-- A literal graph walk with a formal site chart and a relation readout.
    The return and collision equations refer to the actual realization.
    No completeness claim about a lattice implementation is built in. -/
structure Profile {V S R : Type} (Adj : V → V → Prop) (holds : R → Prop) where
  exponent : Nat
  vertex : Nat → V
  site : V → S
  closeRow : R
  collisionRow : Nat → Nat → R
  step : ∀ i < 2 ^ (exponent + 2), Adj (vertex i) (vertex (i + 1))
  close : holds closeRow → vertex (2 ^ (exponent + 2)) = vertex 0
  collision : ∀ i j, i < j → j < 2 ^ (exponent + 2) →
    vertex i = vertex j → holds (collisionRow i j)

theorem Profile.simple {V S R : Type} {Adj : V → V → Prop}
    {holds : R → Prop} (p : Profile (S := S) Adj holds)
    (hc : holds p.closeRow)
    (hne : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) → p.vertex i ≠ p.vertex j) :
    ExistsDyadicCycle Adj := by
  refine ⟨p.exponent, fun i => p.vertex i.val, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hlt : i.val < j.val
    · exact (hne _ _ hlt j.isLt h).elim
    · by_cases hgt : j.val < i.val
      · exact (hne _ _ hgt i.isLt h.symm).elim
      · omega
  · intro i
    have hi := i.isLt
    change Adj (p.vertex i.val) (p.vertex ((i.val + 1) % (2 ^ (p.exponent + 2))))
    by_cases he : i.val + 1 < 2 ^ (p.exponent + 2)
    · rw [Nat.mod_eq_of_lt he]
      exact p.step _ hi
    · have hh : i.val + 1 = 2 ^ (p.exponent + 2) := by omega
      rw [hh, Nat.mod_self, ← p.close hc]
      simpa only [hh] using p.step _ hi

/-- An exact finite derivation. Branches need only cover pairs at equal sites.
    Each child adds the corresponding formal collision row to the hypotheses. -/
inductive Certificate {V S R : Type} (Adj : V → V → Prop) (holds : R → Prop) :
    List R → Prop where
  | impossible {rows : List R} (bad : TrueRows holds rows → False) :
      Certificate (S := S) Adj holds rows
  | tape {rows : List R} (p : Profile (S := S) Adj holds)
      (returns : TrueRows holds rows → holds p.closeRow)
      (child : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) →
        p.site (p.vertex i) = p.site (p.vertex j) →
        Certificate (S := S) Adj holds (p.collisionRow i j :: rows)) :
      Certificate (S := S) Adj holds rows

/-- Actual graph soundness of any finite tree of such literal tapes. -/
theorem Certificate.sound {V S R : Type} {Adj : V → V → Prop}
    {holds : R → Prop} {rows : List R}
    (c : Certificate (S := S) Adj holds rows)
    (h : TrueRows holds rows) : ExistsDyadicCycle Adj := by
  revert h
  induction c with
  | impossible bad => intro h; exact (bad h).elim
  | tape p returns child ih =>
      intro h
      by_cases H : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) → p.vertex i ≠ p.vertex j
      · exact p.simple (returns h) H
      · have clash : ∃ i j, i < j ∧ j < 2 ^ (p.exponent + 2) ∧ p.vertex i = p.vertex j := by
          apply Classical.byContradiction
          intro hn
          apply H
          intro i j ij jj he
          exact hn ⟨i, j, ij, jj, he⟩
        obtain ⟨i, j, ij, jj, he⟩ := clash
        exact ih i j ij jj (congrArg p.site he) (h.push (p.collision i j ij jj he))


/-- Read a formal trace against the actual vertex chart, so neither a
    collision equation nor equality of the endpoints needs to be assumed. -/
def Profile.ofReadout {V S C R : Type} (Adj : V → V → Prop) (holds : R → Prop)
    (exponent : Nat) (vertex : Nat → V) (site : V → S) (coordinate : V → C)
    (formal : Nat → R) (eval : R → C) (difference : R → R → R)
    (holdsDiff : ∀ a b, holds (difference a b) ↔ eval a = eval b)
    (readout : ∀ i ≤ 2 ^ (exponent + 2), coordinate (vertex i) = eval (formal i))
    (separates : ∀ u v, site u = site v → coordinate u = coordinate v → u = v)
    (sameEndSite : site (vertex (2 ^ (exponent + 2))) = site (vertex 0))
    (step : ∀ i < 2 ^ (exponent + 2), Adj (vertex i) (vertex (i + 1))) :
    Profile (S := S) Adj holds where
  exponent := exponent
  vertex := vertex
  site := site
  closeRow := difference (formal (2 ^ (exponent + 2))) (formal 0)
  collisionRow i j := difference (formal i) (formal j)
  step := step
  close h := separates _ _ sameEndSite (by
    rw [readout _ (Nat.le_refl _), readout _ (Nat.zero_le _)]
    exact (holdsDiff _ _).mp h)
  collision i j ij jn he := by
    apply (holdsDiff _ _).mpr
    have hi : i ≤ 2 ^ (exponent + 2) := by omega
    have hj : j ≤ 2 ^ (exponent + 2) := by omega
    rw [← readout i hi, ← readout j hj, he]

/-- One node of an indexed proof DAG. The descent relation is independent
    of the relation checker. Child rows may be a different generating set
    than the parent rows plus the collision, provided that implication
    is proved (e.g. by integer linear combinations). -/
inductive Rule {V S R K : Type} (Adj : V → V → Prop) (holds : R → Prop)
    (rows : K → List R) (descends : K → K → Prop) (key : K) : Prop
  | impossible (bad : TrueRows holds (rows key) → False)
  | tape (p : Profile (S := S) Adj holds)
      (returns : TrueRows holds (rows key) → holds p.closeRow)
      (children : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) →
          p.site (p.vertex i) = p.site (p.vertex j) →
          ∃ target, descends target key ∧
            (TrueRows holds (rows key) → holds (p.collisionRow i j) →
              TrueRows holds (rows target)))

theorem Rule.sound {V S R K : Type} {Adj : V → V → Prop} {holds : R → Prop}
    {rows : K → List R} {descends : K → K → Prop}
    (wf : WellFounded descends)
    (chart : ∀ key, Rule (S := S) Adj holds rows descends key)
    (start : K) (h : TrueRows holds (rows start)) :
    ExistsDyadicCycle Adj := by
  revert h
  refine wf.induction (C := fun key => TrueRows holds (rows key) → ExistsDyadicCycle Adj) start ?_
  intro key ih h
  cases chart key with
  | impossible bad => exact (bad h).elim
  | tape p returns children =>
      by_cases H : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) → p.vertex i ≠ p.vertex j
      · exact p.simple (returns h) H
      · have clash : ∃ i j, i < j ∧ j < 2 ^ (p.exponent + 2) ∧ p.vertex i = p.vertex j := by
          apply Classical.byContradiction
          intro hn
          apply H
          intro i j ij jj he
          exact hn ⟨i, j, ij, jj, he⟩
        obtain ⟨i, j, ij, jj, he⟩ := clash
        obtain ⟨target, lt, transfer⟩ := children i j ij jj (congrArg p.site he)
        exact ih target lt (transfer h (p.collision i j ij jj he))

/-- Specialization for a literal acyclic graph of indexed rules, checked
    via a topological numbering, without duplicating common descendants. -/
theorem Rule.soundOfRank {V S R K : Type} {Adj : V → V → Prop} {holds : R → Prop}
    {rows : K → List R} (rank : K → Nat)
    (chart : ∀ key, Rule (S := S) Adj holds rows (fun a b => rank a < rank b) key)
    (start : K) (h : TrueRows holds (rows start)) :
    ExistsDyadicCycle Adj :=
  Rule.sound (measure rank).wf chart start h

#print axioms Profile.ofReadout
#print axioms Certificate.sound
#print axioms Rule.soundOfRank
end MetabelianTape
