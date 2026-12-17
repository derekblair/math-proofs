import MathProofs.HasseTreedepth.WeftBounds
import MathProofs.HasseTreedepth.WeftClique

/-!
# From depth-two circuits to Clique: the map, its correctness and its bounds

The second step of the reduction of Downey and Fellows from weighted weft-one satisfiability to
Clique, for the circuits of depth at most two: the graph of `WeftClique.lean` on the narrow normal
form of `WeftBounds.lean`.

* `nfOf d C`: the normal form of `C`, the clauses of the profile of its output at budget `d`.
* `wcsOKN d C`: `C` is well formed and the profile of its output at budget `d` has flag true. By
  `prof_ok` and `prof_total`, for a well-formed circuit this says exactly that its depth is at most
  `d` and its weft at most one, so the reduction does not have to compute the levels.
* `wcsMap d (C, k)`: the Clique instance `(wcGraph k (nfOf d C) C.n |nfOf d C| 4 (nfR C), wcsK |nfOf d C| k)`
  when `wcsOKN d C`, and the graph without vertices with `k = 1`, a no-instance, otherwise.
* `wcsMap_correct`: for `d ≤ 2`, `(wcs d).Yes (C, k) ↔ clique.Yes (wcsMap d (C, k))`.
* `wcsMap_param_le`, `wcsMap_size_le`: the parameter of the image is bounded by a function of `k`,
  and its size by a function of `k` times the cube of the size of the code.
* `wcsReductionOf`: the FPT reduction from `wcs d`, `d ≤ 2`, to Clique in every cost model, given
  that the map is computable in FPT time. The running time is not proved here.
* `w1Hard_clique_of_three`: with the maps computable in FPT time, Clique is W[1]-hard as soon as
  every `wcs d` with `d ≥ 3` has an FPT reduction to Clique.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The map -/

/-- The profile of the output node at budget `d`. -/
def outProf (d : ℕ) (C : Circuit) : Prof × Bool := prof d C (C.n + C.gates.length - 1)

/-- **The normal form of `C` at budget `d`**: the clauses of the profile of its output. -/
def nfOf (d : ℕ) (C : Circuit) : List (List Leaf) := (outProf d C).1.cnf

/-- The bound on the rows of the large gates of the normal form of `C`; at least one. -/
def nfR (C : Circuit) : ℕ := max 1 (4 * maxIn C)

/-- The number of levels of the graph: the slots and, for each clause, a selection, a certificate
for each pair of slots, and each gap. -/
def wcsK (m k : ℕ) : ℕ := k + m * (1 + k * k + (k + 1))

/-- A graph without vertices. -/
def noGraph : GraphCode := ⟨0, fun i => i.elim0⟩

/-- The circuit is well formed and the profile of its output at budget `d` has flag true. -/
def wcsOKN (d : ℕ) (C : Circuit) : Bool :=
  decide (0 < C.gates.length) &&
    ((List.range C.gates.length).map fun i => gateOK C.n i (C.gates.getD i Gate.dflt)).all id &&
    (outProf d C).2

/-- **The Clique instance of the circuit `C` and the weight `k`, at budget `d`.** -/
def wcsMap (d : ℕ) (q : Circuit × ℕ) : GraphCode × ℕ :=
  bif wcsOKN d q.1 then
    (wcGraph q.2 (nfOf d q.1) q.1.n (nfOf d q.1).length 4 (nfR q.1), wcsK (nfOf d q.1).length q.2)
  else (noGraph, 1)

/-! ### The check -/

theorem all_map_id_iff {α : Type} {l : List α} {f : α → Bool} :
    (l.map f).all id = true ↔ ∀ a ∈ l, f a = true := by
  simp [List.all_eq_true]

theorem wcsOKN_eq_true (d : ℕ) (C : Circuit) :
    wcsOKN d C = true ↔ C.WellFormed ∧ (outProf d C).2 = true := by
  unfold wcsOKN
  rw [Bool.and_eq_true, Bool.and_eq_true, all_map_id_iff]
  constructor
  · rintro ⟨⟨h0, hall⟩, hflag⟩
    have h0' : 0 < C.gates.length := by simpa using h0
    exact ⟨(Circuit.wellFormed_iff C).2 ⟨h0', fun i hi => hall i (List.mem_range.2 hi)⟩, hflag⟩
  · rintro ⟨hw, hflag⟩
    obtain ⟨h0, hall⟩ := (Circuit.wellFormed_iff C).1 hw
    exact ⟨⟨by simpa using h0, fun i hi => hall i (List.mem_range.1 hi)⟩, hflag⟩

/-- A well-formed circuit whose output profile at budget `d` has flag true has depth at most `d`
and weft at most one. -/
theorem outProf_facts {d : ℕ} {C : Circuit} {p : Prof} (hw : C.WellFormed)
    (hp : outProf d C = (p, true)) : C.weft ≤ 1 ∧ C.depth ≤ d := by
  obtain ⟨hne, -⟩ := (Circuit.wellFormed_iff C).1 hw
  obtain ⟨-, hlev1, hlevw, -, -, -, -⟩ :=
    prof_ok d C (C.n + C.gates.length - 1) p (List.replicate C.n false) List.length_replicate hp
  have h1 : C.depth ≤ d := by
    unfold Circuit.depth
    rw [Circuit.levels_last C _ hne]
    exact hlev1
  have h2 : C.weft ≤ 1 := by
    unfold Circuit.weft
    rw [Circuit.levels_last C _ hne]
    exact hlevw
  exact ⟨h2, h1⟩

/-! ### Correctness -/

theorem noGraph_yes : ¬ clique.Yes (noGraph, 1) := by
  rintro ⟨s, hs⟩
  have h1 : s.card = 0 := by
    have h := Finset.card_le_univ s
    rw [Fintype.card_fin] at h
    exact Nat.le_zero.1 h
  have h2 := hs.card_eq
  omega

/-- **Correctness of the map.** For `d ≤ 2`, the circuit is a yes-instance of weighted
satisfiability at depth `d` iff its Clique instance is. -/
theorem wcsMap_correct {d : ℕ} (hd : d ≤ 2) (q : Circuit × ℕ) :
    (wcs d).Yes q ↔ clique.Yes (wcsMap d q) := by
  obtain ⟨C, k⟩ := q
  by_cases h : wcsOKN d C = true
  · obtain ⟨hw, hflag⟩ := (wcsOKN_eq_true d C).1 h
    obtain ⟨hne, hall⟩ := (Circuit.wellFormed_iff C).1 hw
    have hp : outProf d C = ((outProf d C).1, true) := pair_of_flag hflag
    obtain ⟨hweft, hdepth⟩ := outProf_facts hw hp
    obtain ⟨p, hp2, -, hcl, hwidth, hrows, hbelow, hval⟩ :=
      prof_le_two_output hd C hne hall hweft hdepth
    have hpq : (outProf d C).1 = p := (Prod.mk.inj (hp.symm.trans hp2)).1
    have hnf : nfOf d C = p.cnf := by rw [nfOf, hpq]
    have step1 : (wcs d).Yes (C, k) ↔
        ∃ x : Fin C.n → Bool, (univ.filter fun i => x i = true).card = k ∧
          cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = true := by
      constructor
      · rintro ⟨-, -, -, x, hx1, hx2⟩
        exact ⟨x, hx1, by rw [hval x]; exact hx2⟩
      · rintro ⟨x, hx1, hx2⟩
        exact ⟨hw, hweft, hdepth, x, hx1, by rw [← hval x]; exact hx2⟩
    simp only [wcsMap, h, Bool.cond_true, clique, wcsK, hnf, nfR]
    rw [step1, wcGraph_iff (le_max_left _ _) hcl
      (fun cl hcl z hz => (hrows cl hcl z hz).trans (le_max_right _ _)) hwidth hbelow]
  · have hfalse : wcsOKN d C = false := Bool.eq_false_iff.2 h
    simp only [wcsMap, hfalse, Bool.cond_false, wcs]
    constructor
    · rintro ⟨hw, hweft, hdepth, -⟩
      exfalso
      apply h
      apply (wcsOKN_eq_true d C).2
      refine ⟨hw, ?_⟩
      obtain ⟨p, hp, -⟩ := prof_output d C hw.1 ((Circuit.wellFormed_iff C).1 hw).2 hweft hdepth
      show (prof d C (C.n + C.gates.length - 1)).2 = true
      rw [hp]
    · intro hcl
      exact absurd hcl noGraph_yes

/-! ### The bounds -/

theorem maxIn_le_csize (C : Circuit) : maxIn C ≤ csize C := by
  unfold maxIn
  refine (List.foldr_max_le_iff _ _ _).2 fun a ha => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
  have h1 : g.ins.length ≤ csize g.ins := length_le_csize _
  have h2 : csize g.ins ≤ csize (Gate.toData g) := by
    have h := csize_snd_le (Gate.toData g)
    exact h
  have h3 : csize g ≤ csize C.gates := csize_le_of_mem hg
  have h4 : csize C.gates ≤ csize (Circuit.toData C) := by
    have h := csize_snd_le (Circuit.toData C)
    exact h
  have h5 : csize (Circuit.toData C) = csize C := rfl
  have h6 : csize (Gate.toData g) = csize g := rfl
  omega

theorem csize_Circuit (C : Circuit) : csize C = (C.n + 1) + csize C.gates + 1 := rfl

theorem n_le_csize (C : Circuit) : C.n ≤ csize C := by
  rw [csize_Circuit]
  omega

/-- In the case that passes the check, the circuit is a well-formed weft-one circuit of depth `d`
and its normal form has at most `2 ^ 4` clauses. -/
theorem wcsOKN_facts {d : ℕ} (hd : d ≤ 2) (C : Circuit) (h : wcsOKN d C = true) :
    C.WellFormed ∧ C.weft ≤ 1 ∧ C.depth ≤ d ∧ (nfOf d C).length ≤ 2 ^ 4 := by
  obtain ⟨hw, hflag⟩ := (wcsOKN_eq_true d C).1 h
  have hp : outProf d C = ((outProf d C).1, true) := pair_of_flag hflag
  obtain ⟨hne, hall⟩ := (Circuit.wellFormed_iff C).1 hw
  obtain ⟨hweft, hdepth⟩ := outProf_facts hw hp
  obtain ⟨p, hp2, hlen, -⟩ := prof_le_two_output hd C hne hall hweft hdepth
  have hpq : (outProf d C).1 = p := (Prod.mk.inj (hp.symm.trans hp2)).1
  exact ⟨hw, hweft, hdepth, by rw [nfOf, hpq]; exact hlen⟩

theorem card_sub_le {α : Type} [Fintype α] (p : α → Bool) :
    Fintype.card {q : α // p q = true} ≤ Fintype.card α :=
  Fintype.card_le_of_injective (fun q : {q : α // p q = true} => q.1) fun _ _ h => Subtype.ext h

theorem card_fin_prod (m W R k : ℕ) :
    Fintype.card (Fin m × Fin W × Fin R × Fin (k + 1) × Fin (k + 1)) ≤
      m * W * R * (k + 1) * (k + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem card_slotR (k n : ℕ) : Fintype.card (SlotR k n) ≤ k * n := by
  refine le_trans (Fintype.card_le_of_injective (fun q : SlotR k n => (q.s, q.u))
    fun a b h => ?_) ?_
  · obtain ⟨⟨s, u⟩, ⟨s1, u1⟩⟩ := a, b
    simp_all
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact le_rfl

theorem card_selR (m W R k : ℕ) :
    Fintype.card (SelR m W R k) ≤ m * W * R * (k + 1) * (k + 1) := by
  refine le_trans (Fintype.card_le_of_injective
    (fun q : SelR m W R k => (q.i, q.j, q.r, q.p1, q.p2)) fun a b h => ?_) (card_fin_prod m W R k)
  obtain ⟨⟨i, j, r, p1, p2⟩, ⟨i1, j1, r1, q1, q2⟩⟩ := a, b
  simp_all

theorem card_negR (m k W R n : ℕ) :
    Fintype.card (NegR m k W R n) ≤ m * k * k * W * R * n * n := by
  refine le_trans (Fintype.card_le_of_injective
    (fun q : NegR m k W R n => (q.i, q.s, q.s', q.j, q.r, q.u, q.u')) fun a b h => ?_) ?_
  · obtain ⟨⟨i, s, s2, j, r, u, u2⟩, ⟨i1, s1, s3, j1, r1, u1, u3⟩⟩ := a, b
    simp_all
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith

theorem card_gapR (m k W n : ℕ) :
    Fintype.card (GapR m k W n) ≤ m * (k + 1) * W * (n + 1) * (n + 1) := by
  refine le_trans (Fintype.card_le_of_injective
    (fun q : GapR m k W n => (q.i, q.g, q.j, q.lo, q.hi)) fun a b h => ?_) ?_
  · obtain ⟨⟨i, g, j, lo, hi⟩, ⟨i1, g1, j1, lo1, hi1⟩⟩ := a, b
    simp_all
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith

/-- **The number of vertices of the graph** is at most the number of slots and, for each clause,
the numbers of selections, certificates and gaps. -/
theorem card_Vert_le (k n m W R : ℕ) (cnf : List (List Leaf)) :
    Fintype.card (Vert k n m W R cnf) ≤
      k * n + m * W * R * (k + 1) * (k + 1) + m * k * k * W * R * n * n +
        m * (k + 1) * W * (n + 1) * (n + 1) := by
  have h1 := card_slotR k n
  have h2 : Fintype.card (SelV k m W R cnf) ≤ m * W * R * (k + 1) * (k + 1) :=
    (card_sub_le _).trans (card_selR m W R k)
  have h3 : Fintype.card (NegV m k W R n cnf) ≤ m * k * k * W * R * n * n :=
    (card_sub_le _).trans (card_negR m k W R n)
  have h4 : Fintype.card (GapV k m W n cnf) ≤ m * (k + 1) * W * (n + 1) * (n + 1) :=
    (card_sub_le _).trans (card_gapR m k W n)
  unfold Vert
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  omega

/-- The bound on the parameter of the image. -/
def wcsParamBound (k : ℕ) : ℕ := k + 16 * (k * k + k + 2)

theorem wcsK_le (m k : ℕ) (hm : m ≤ 16) : wcsK m k ≤ wcsParamBound k := by
  have h : m * (1 + k * k + (k + 1)) ≤ 16 * (k * k + k + 2) := by nlinarith
  unfold wcsK wcsParamBound
  omega

theorem wcsMap_param_le {d : ℕ} (hd : d ≤ 2) (q : Circuit × ℕ) :
    (wcsMap d q).2 ≤ wcsParamBound q.2 := by
  by_cases h : wcsOKN d q.1 = true
  · have hlen := (wcsOKN_facts hd q.1 h).2.2.2
    have hle := wcsK_le (nfOf d q.1).length q.2 ((le_of_eq (by norm_num)).trans hlen)
    simp only [wcsMap, h, Bool.cond_true]
    exact hle
  · simp only [wcsMap, Bool.eq_false_iff.2 h, Bool.cond_false]
    dsimp only [wcsParamBound]
    omega

/-- **The sizes of the images** are bounded by a function of the parameter times the cube of the
size of the code. -/
theorem wcsMap_size_le {d : ℕ} (hd : d ≤ 2) :
    FPTBound (wcs d).toParameterized fun q => clique.size (wcsMap d q) := by
  refine ⟨fun k => 1000 * (k + 1) ^ 2, 3, fun q => ?_⟩
  obtain ⟨C, k⟩ := q
  by_cases h : wcsOKN d C = true
  · have hf := wcsOKN_facts hd C h
    have hlen : (nfOf d C).length ≤ 16 := (le_of_eq (by norm_num)).trans hf.2.2.2
    have hcard := wcGraph_m k (nfOf d C) C.n (nfOf d C).length 4 (nfR C)
    have hcardle := card_Vert_le k C.n (nfOf d C).length 4 (nfR C) (nfOf d C)
    have hmax : maxIn C ≤ csize (C, k) := (maxIn_le_csize C).trans (csize_fst_le (C, k))
    have hnC0 : C.n ≤ csize (C, k) := by
      have h2 := csize_fst_le (C, k)
      have h3 : (C, k).1 = C := rfl
      rw [h3] at h2
      exact (n_le_csize C).trans h2
    have hnC : C.n ≤ csize (C, k) + 1 := hnC0.trans (Nat.le_add_right _ 1)
    have hR : nfR C ≤ 4 * (csize (C, k) + 1) := by
      rw [nfR]
      omega
    have hS1 : (1 : ℕ) ≤ csize (C, k) + 1 := Nat.succ_pos _
    have hS2 : (csize (C, k) + 1) * (csize (C, k) + 1) ≤
        (csize (C, k) + 1) * (csize (C, k) + 1) * (csize (C, k) + 1) :=
      Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one hS1)
    have hST : csize (C, k) + 1 ≤ (csize (C, k) + 1) * (csize (C, k) + 1) * (csize (C, k) + 1) :=
      (Nat.le_mul_self _).trans hS2
    have e0 : k * C.n ≤ (k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
        (csize (C, k) + 1)) :=
      Nat.mul_le_mul (by nlinarith) (hnC.trans hST)
    have e1 : (nfOf d C).length * 4 * (nfR C) * (k + 1) * (k + 1) ≤
        256 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
          (csize (C, k) + 1))) := by
      calc (nfOf d C).length * 4 * (nfR C) * (k + 1) * (k + 1)
          = ((nfOf d C).length * 4 * (nfR C)) * ((k + 1) * (k + 1)) := by ring
        _ ≤ (16 * 4 * (4 * (csize (C, k) + 1))) * ((k + 1) * (k + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlen (le_refl _)) hR) (le_refl _)
        _ = 256 * (((k + 1) * (k + 1)) * (csize (C, k) + 1)) := by ring
        _ ≤ 256 * (((k + 1) * (k + 1)) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hST)
        _ = 256 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := by ring
    have e2 : (nfOf d C).length * k * k * 4 * (nfR C) * C.n * C.n ≤
        256 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
          (csize (C, k) + 1))) := by
      calc (nfOf d C).length * k * k * 4 * (nfR C) * C.n * C.n
          = (((nfOf d C).length * (k * k)) * 4 * (nfR C)) * (C.n * C.n) := by ring
        _ ≤ ((16 * ((k + 1) * (k + 1))) * 4 * (4 * (csize (C, k) + 1))) *
              ((csize (C, k) + 1) * (csize (C, k) + 1)) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ (le_refl _)) hR) ?_
            · exact Nat.mul_le_mul hlen (by nlinarith)
            · exact Nat.mul_le_mul (by omega) (by omega)
        _ = 256 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := by ring
    have e3 : (nfOf d C).length * (k + 1) * 4 * (C.n + 1) * (C.n + 1) ≤
        64 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
          (csize (C, k) + 1))) := by
      calc (nfOf d C).length * (k + 1) * 4 * (C.n + 1) * (C.n + 1)
          = (((nfOf d C).length * 4) * (k + 1)) * ((C.n + 1) * (C.n + 1)) := by ring
        _ ≤ ((16 * 4) * ((k + 1) * (k + 1))) * ((csize (C, k) + 1) * (csize (C, k) + 1)) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlen (le_refl _)) ?_) ?_
            · nlinarith
            · exact Nat.mul_le_mul (Nat.add_le_add_right hnC0 1) (Nat.add_le_add_right hnC0 1)
        _ = 64 * (((k + 1) * (k + 1)) * ((csize (C, k) + 1) * (csize (C, k) + 1))) := by ring
        _ ≤ 64 * (((k + 1) * (k + 1)) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS2)
        _ = 64 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := by ring
    have eK : wcsK (nfOf d C).length k ≤
        33 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) * (csize (C, k) + 1))) := by
      have hK1 := wcsK_le (nfOf d C).length k hlen
      have hK2 : wcsK (nfOf d C).length k ≤ 33 * ((k + 1) * (k + 1)) := by
        unfold wcsParamBound at hK1
        nlinarith
      calc wcsK (nfOf d C).length k ≤ 33 * ((k + 1) * (k + 1)) := hK2
        _ = 33 * (((k + 1) * (k + 1)) * 1) := by ring
        _ ≤ 33 * (((k + 1) * (k + 1)) * (csize (C, k) + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS1)
        _ ≤ 33 * (((k + 1) * (k + 1)) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hST)
        _ = 33 * ((k + 1) * (k + 1) * ((csize (C, k) + 1) * (csize (C, k) + 1) *
              (csize (C, k) + 1))) := by ring
    simp only [wcsMap, h, Bool.cond_true, clique, wcs]
    rw [hcard]
    have hgoal : 1000 * ((k : ℕ) + 1) ^ 2 * (csize (C, k) + 1) ^ 3 = 1000 * ((k + 1) * (k + 1) *
        ((csize (C, k) + 1) * (csize (C, k) + 1) * (csize (C, k) + 1))) := by ring
    rw [hgoal]
    refine le_trans (Nat.add_le_add hcardle (le_refl _)) ?_
    set T := (csize (C, k) + 1) * (csize (C, k) + 1) * (csize (C, k) + 1) with hT
    nlinarith
  · simp only [wcsMap, Bool.eq_false_iff.2 h, Bool.cond_false, clique]
    show noGraph.m + 1 ≤ 1000 * ((k : ℕ) + 1) ^ 2 * (csize (C, k) + 1) ^ 3
    rw [show noGraph.m = 0 from rfl]
    have h1 : (1 : ℕ) ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : (1 : ℕ) ≤ (csize (C, k) + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
/-! ### The reduction -/

/-- **The reduction from the circuits of depth at most two to Clique**, in every cost model,
given that the map is computable in FPT time. -/
def wcsReductionOf (M : CostModel) {d : ℕ} (hd : d ≤ 2)
    (hmap : FPTComputable M (wcs d).toParameterized (wcsMap d)) : FPTReduction M (wcs d) clique where
  map := wcsMap d
  correct := wcsMap_correct hd
  computable := hmap
  paramBound := wcsParamBound
  param_le := wcsMap_param_le hd
  size_le := wcsMap_size_le hd

/-- **What remains cited.** With the maps computable in FPT time, Clique is W[1]-hard as soon as
every circuit problem of depth at least three has an FPT reduction to Clique. -/
theorem w1Hard_clique_of_three (hmap : ∀ d ≤ 2, FPTComputable M (wcs d).toParameterized (wcsMap d))
    (h : ∀ d, 3 ≤ d → Nonempty (FPTReduction M (wcs d) clique)) : W1Hard M clique := by
  rw [w1Hard_iff]
  intro d
  by_cases hd : d ≤ 2
  · exact ⟨wcsReductionOf M hd (hmap d hd)⟩
  · exact h d (by omega)

end Param

end HasseTreedepth
