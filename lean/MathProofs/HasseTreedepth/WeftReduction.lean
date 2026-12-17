import MathProofs.HasseTreedepth.WeftBounds
import MathProofs.HasseTreedepth.WeftClique

/-!
# From depth-two circuits to Clique: the map and its correctness

The second step of the reduction of Downey and Fellows from weighted weft-one satisfiability to
Clique, for the circuits of depth at most two: the graph of `WeftClique.lean` on the narrow normal
form of `WeftBounds.lean`.

* `nfOf C`: the normal form of `C`, the clauses of the profile of its output at budget two.
* `wcsOKN C`: `C` is well formed and the profile of its output has flag true. By `prof_ok` and
  `prof_total`, for a well-formed circuit this says exactly that its depth is at most two and its
  weft at most one, so the reduction does not have to compute the levels.
* `wcsMap (C, k)`: the Clique instance `(wcGraph k (nfOf C) C.n |nfOf C| 4 (nfR C), wcsK |nfOf C| k)`
  when `wcsOKN C`, and the graph without vertices with `k = 1`, a no-instance, otherwise.
* `wcsMap_correct`: `(wcs 2).Yes (C, k) ↔ clique.Yes (wcsMap (C, k))`.

The running time of `wcsMap` is proved in `BuildWeftClique.lean`.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The map -/

/-- The profile of the output node at budget two. -/
def outProf (C : Circuit) : Prof × Bool := prof 2 C (C.n + C.gates.length - 1)

/-- **The normal form of `C`**: the clauses of the profile of its output at budget two. -/
def nfOf (C : Circuit) : List (List Leaf) := (outProf C).1.cnf

/-- The bound on the rows of the large gates of the normal form of `C`; at least one. -/
def nfR (C : Circuit) : ℕ := max 1 (4 * maxIn C)

/-- The number of levels of the graph: the slots and, for each clause, a selection, a certificate
for each pair of slots, and each gap. -/
def wcsK (m k : ℕ) : ℕ := k + m * (1 + k * k + (k + 1))

/-- A graph without vertices. -/
def noGraph : GraphCode := ⟨0, fun i => i.elim0⟩

/-- The circuit is well formed and the profile of its output has flag true. -/
def wcsOKN (C : Circuit) : Bool :=
  decide (0 < C.gates.length) &&
    ((List.range C.gates.length).map fun i => gateOK C.n i (C.gates.getD i Gate.dflt)).all id &&
    (outProf C).2

/-- **The Clique instance of the circuit `C` and the weight `k`.** -/
def wcsMap (q : Circuit × ℕ) : GraphCode × ℕ :=
  bif wcsOKN q.1 then
    (wcGraph q.2 (nfOf q.1) q.1.n (nfOf q.1).length 4 (nfR q.1), wcsK (nfOf q.1).length q.2)
  else (noGraph, 1)

/-! ### The check -/

theorem all_map_id_iff {α : Type} {l : List α} {f : α → Bool} :
    (l.map f).all id = true ↔ ∀ a ∈ l, f a = true := by
  simp [List.all_eq_true]

theorem wcsOKN_eq_true (C : Circuit) :
    wcsOKN C = true ↔ C.WellFormed ∧ (outProf C).2 = true := by
  unfold wcsOKN
  rw [Bool.and_eq_true, Bool.and_eq_true, all_map_id_iff]
  constructor
  · rintro ⟨⟨h0, hall⟩, hflag⟩
    have h0' : 0 < C.gates.length := by simpa using h0
    exact ⟨(Circuit.wellFormed_iff C).2 ⟨h0', fun i hi => hall i (List.mem_range.2 hi)⟩, hflag⟩
  · rintro ⟨hw, hflag⟩
    obtain ⟨h0, hall⟩ := (Circuit.wellFormed_iff C).1 hw
    exact ⟨⟨by simpa using h0, fun i hi => hall i (List.mem_range.1 hi)⟩, hflag⟩

/-- A well-formed circuit whose output profile has flag true has depth at most two and weft at
most one, and its profile has the value of the output. -/
theorem outProf_facts {C : Circuit} {p : Prof} (hw : C.WellFormed) (hp : outProf C = (p, true)) :
    C.weft ≤ 1 ∧ C.depth ≤ 2 ∧
      ∀ x : Fin C.n → Bool,
        cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = C.output x := by
  obtain ⟨hne, -⟩ := (Circuit.wellFormed_iff C).1 hw
  obtain ⟨-, hlev1, hlevw, -, -, -, -⟩ :=
    prof_ok 2 C (C.n + C.gates.length - 1) p (List.replicate C.n false) List.length_replicate hp
  have h1 : C.depth ≤ 2 := by
    unfold Circuit.depth
    rw [Circuit.levels_last C _ hne]
    exact hlev1
  have h2 : C.weft ≤ 1 := by
    unfold Circuit.weft
    rw [Circuit.levels_last C _ hne]
    exact hlevw
  refine ⟨h2, h1, fun x => ?_⟩
  obtain ⟨-, -, -, -, -, hval, hnode⟩ :=
    prof_ok 2 C (C.n + C.gates.length - 1) p (List.ofFn x) List.length_ofFn hp
  have hag : p.Agrees C.n := Prof.agrees_of_below hnode.2.2.2
  have hagree : p.eval (fun a => (List.ofFn x).getD a false) =
      p.eval (fun j => (C.values (List.ofFn x)).getD j false) :=
    hag _ _ fun v hv => (Circuit.values_prefix C _ (by simpa using hv)).symm
  rw [Circuit.output_eq_getD C x hne]
  exact hagree.trans hval.symm

/-! ### Correctness -/

theorem noGraph_yes : ¬ clique.Yes (noGraph, 1) := by
  rintro ⟨s, hs⟩
  have h1 : s.card = 0 := by
    have h := Finset.card_le_univ s
    rw [Fintype.card_fin] at h
    exact Nat.le_zero.1 h
  have h2 := hs.card_eq
  omega

/-- **Correctness of the map.** The circuit is a yes-instance of weighted satisfiability at depth
two iff its Clique instance is. -/
theorem wcsMap_correct (q : Circuit × ℕ) : (wcs 2).Yes q ↔ clique.Yes (wcsMap q) := by
  obtain ⟨C, k⟩ := q
  by_cases hok : wcsOKN C = true
  · obtain ⟨hw, hflag⟩ := (wcsOKN_eq_true C).1 hok
    obtain ⟨hne, hall⟩ := (Circuit.wellFormed_iff C).1 hw
    have hp : outProf C = ((outProf C).1, true) := pair_of_flag hflag
    obtain ⟨hweft, hdepth, -⟩ := outProf_facts hw hp
    obtain ⟨p, hp2, -, hcl, hwidth, hrows, hbelow, -⟩ :=
      prof_two_output C hne hall hweft hdepth
    have hp2' : outProf C = (p, true) := hp2
    obtain ⟨-, -, hval⟩ := outProf_facts hw hp2'
    have hpq : (outProf C).1 = p := (Prod.mk.inj hp2').1
    have hnf : nfOf C = p.cnf := by rw [nfOf, hpq]
    have step1 : (wcs 2).Yes (C, k) ↔
        ∃ x : Fin C.n → Bool, (univ.filter fun i => x i = true).card = k ∧
          cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = true := by
      constructor
      · rintro ⟨-, -, -, x, hx1, hx2⟩
        exact ⟨x, hx1, by rw [hval x]; exact hx2⟩
      · rintro ⟨x, hx1, hx2⟩
        exact ⟨hw, hweft, hdepth, x, hx1, by rw [← hval x]; exact hx2⟩
    simp only [wcsMap, hok, Bool.cond_true, clique, wcsK, hnf, nfR]
    rw [step1, wcGraph_iff (le_max_left _ _) hcl
      (fun cl hcl z hz => (hrows cl hcl z hz).trans (le_max_right _ _)) hwidth hbelow]
  · have hfalse : wcsOKN C = false := Bool.eq_false_iff.2 hok
    simp only [wcsMap, hfalse, Bool.cond_false, wcs]
    constructor
    · rintro ⟨hw, hweft, hdepth, -⟩
      exfalso
      apply hok
      apply (wcsOKN_eq_true C).2
      refine ⟨hw, ?_⟩
      obtain ⟨p, hp, -⟩ := prof_output 2 C hw.1 ((Circuit.wellFormed_iff C).1 hw).2 hweft hdepth
      show (prof 2 C (C.n + C.gates.length - 1)).2 = true
      rw [hp]
    · intro h
      exact absurd h noGraph_yes

end Param

end HasseTreedepth
