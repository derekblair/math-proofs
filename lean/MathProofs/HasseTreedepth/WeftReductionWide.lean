import MathProofs.HasseTreedepth.BuildWeftClique
import MathProofs.HasseTreedepth.WeftCliqueWide

/-!
# From the circuits of every depth to Clique: the map, its correctness and its bounds

The reduction of Downey and Fellows from weighted weft-one satisfiability to Clique, for the
circuits of **every** depth `d`: the graph of `WeftCliqueWide.lean` on the normal form of
`WeftOne.lean` at budget `d`, whose rows have at most `2 ^ d` literals. The map `wcsMapW d` is
defined for every `d`; its correctness and its bounds are proved for every `d`.

* `nfRows cnf`: the bound on the rows of the leaves of a list of clauses: one, or the largest
  number of rows of a leaf (`lits_length_le_nfRows`); it is polynomial in the size of the clauses
  (`polyIn_nfRows`).
* `wcsKW m k w`: the number of levels of the graph, the size of the clique.
* `wcsMapW d (C, k)`: the Clique instance of the graph of the normal form at budget `d` when
  `wcsOKN d C`, and the graph without vertices with `k = 1`, a no-instance, otherwise.
* `wcsMapW_correct`: for every `d`, `(wcs d).Yes (C, k) ↔ clique.Yes (wcsMapW d (C, k))`.
* `wcsMapW_param_le`, `wcsMapW_size_le`: the parameter of the image is bounded by a function of
  `k`, and its size by a function of `k` times a power of the size of the code.

The running time of the map is the input of `wcsReductionOfW` and of `w1Hard_clique_of_mapsW`
here; `BuildWeftCliqueWide.lean` proves it from the laws of the cost model.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The rows of the normal form -/

/-- The bound on the rows of the leaves of a list of clauses: at least one, and the largest number
of rows of a leaf. -/
def nfRows (cnf : List (List Leaf)) : ℕ :=
  max 1 (((cnf.flatMap id).map (fun z => z.g.lits.length)).foldr max 0)

theorem nfRows_pos (cnf : List (List Leaf)) : 1 ≤ nfRows cnf := Nat.le_max_left _ _

/-- The number of rows of a leaf of the clauses is below the bound. -/
theorem lits_length_le_nfRows {cnf : List (List Leaf)} {cl : List Leaf} {z : Leaf}
    (hcl : cl ∈ cnf) (hz : z ∈ cl) : z.g.lits.length ≤ nfRows cnf := by
  refine le_trans (List.foldr_max_ge (f := fun z => z.g.lits.length) (l := cnf.flatMap id)
    (List.mem_flatMap_of_mem hcl hz)) (Nat.le_max_right _ _)

/-- A value of an element of a list is below the sum of the values of the list. -/
theorem List.le_sum_map_of_mem {α : Type} (f : α → ℕ) : ∀ {l : List α} {a : α}, a ∈ l →
    f a ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro a h
    exact absurd h (List.not_mem_nil)
  | cons b l ih =>
    intro a h
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.map_cons, List.sum_cons]
      omega
    · rw [List.map_cons, List.sum_cons]
      exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- The number of rows of a leaf is below the size of its code. -/
theorem csize_leaf_ge (z : Leaf) : z.g.lits.length ≤ csize z := by
  have h1 := length_le_csize z.g.lits
  have h2 : csize z.g.lits ≤ csize (Big.toData z.g) := by
    have h := csize_snd_le (Big.toData z.g)
    exact h
  have h3 : csize (Big.toData z.g) = csize z.g := rfl
  have h4 : csize (Leaf.toData z).2.2 ≤ csize (Leaf.toData z) :=
    Nat.le_trans (csize_snd_le (Leaf.toData z).2) (csize_snd_le (Leaf.toData z))
  have h4' : csize (Leaf.toData z).2.2 = csize z.g := rfl
  have h5 : csize (Leaf.toData z) = csize z := rfl
  omega

/-- The bound on the rows is below one more than the size of the clauses. -/
theorem nfRows_le (cnf : List (List Leaf)) : nfRows cnf ≤ csize cnf + 1 := by
  have h0 : nfRows cnf = max 1 (((cnf.flatMap id).map (fun z => z.g.lits.length)).foldr max 0) :=
    rfl
  rw [h0, Nat.max_le]
  constructor
  · omega
  have h1 : ((cnf.flatMap id).map (fun z => z.g.lits.length)).foldr max 0 ≤
      ((cnf.flatMap id).map csize).sum := by
    refine List.le_foldr_max ?_
    intro z hz
    obtain ⟨cl, hclm, hzc⟩ := List.mem_flatMap.1 hz
    exact le_trans (csize_leaf_ge z)
      (List.le_sum_map_of_mem csize (List.mem_flatMap_of_mem hclm (show z ∈ cl from hzc)))
  have h2 := (csize_list (cnf.flatMap id)).symm
  have h3 : csize (cnf.flatMap id) ≤ csize cnf := by
    rw [← List.flatten_eq_flatMap]
    exact csize_flatten_le cnf
  omega

/-- The clauses of the normal form at a budget have size below the size of the profiles of all the
nodes at that budget, up to a constant. -/
theorem csize_nfOf_le (d : ℕ) (C : Circuit) :
    csize (nfOf d C) ≤ csize (profsAt d C) + (csize (Prof.dflt, false) + 4) := by
  have h1 : csize (nfOf d C) ≤ csize (outProf d C).1 := by
    rw [nfOf]
    exact csize_cnf_le _
  have h2 : csize (outProf d C).1 ≤ csize (outProf d C) + 3 := by
    have hp := csize_pair_le (outProf d C).1 (outProf d C).2
    rw [Prod.mk.eta] at hp
    have hf := csize_fst_le (outProf d C)
    omega
  rw [outProf_eq] at h1 h2
  have h3 := csize_getD_le (profsAt d C) (C.n + C.gates.length - 1) (Prof.dflt, false)
  omega

/-- **The bound on the rows of the normal form at a budget** is polynomial in the size of the
circuit. -/
theorem polyIn_nfRows (d : ℕ) : PolyIn (fun C : Circuit => nfRows (nfOf d C)) csize := by
  obtain ⟨C0, e0, hC0⟩ := polyIn_csize_profsAt d
  refine ⟨C0 + (csize (Prof.dflt, false) + 5), e0, fun C => ?_⟩
  show nfRows (nfOf d C) ≤ (C0 + (csize (Prof.dflt, false) + 5)) * (csize C + 1) ^ e0
  have h1 := nfRows_le (nfOf d C)
  have h2 := csize_nfOf_le d C
  have h3 : csize (profsAt d C) ≤ C0 * (csize C + 1) ^ e0 := hC0 C
  have hS1 : 1 ≤ (csize C + 1) ^ e0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h4 : (C0 + (csize (Prof.dflt, false) + 5)) * (csize C + 1) ^ e0 =
      C0 * (csize C + 1) ^ e0 + (csize (Prof.dflt, false) + 5) * (csize C + 1) ^ e0 := by ring
  have h5 : csize (Prof.dflt, false) + 5 ≤
      (csize (Prof.dflt, false) + 5) * (csize C + 1) ^ e0 := Nat.le_mul_of_pos_right _ hS1
  rw [h4]
  omega


/-! ### The map -/

/-- The number of levels of the graph: the slots and, for each clause, a selection level and a
certificate level for each tuple of places. -/
def wcsKW (m k w : ℕ) : ℕ := k + m * (1 + (2 * k + 1) ^ w)

/-- The bound on the parameter of the image at the budget `d`. -/
def wcsParamBoundW (d k : ℕ) : ℕ := k + 2 ^ (2 ^ d) * (1 + (2 * k + 1) ^ (2 ^ d))

/-- **The Clique instance of the circuit `C` and the weight `k` at the budget `d`**: the graph of
the normal form, whose rows have at most `2 ^ d` literals. -/
def wcsMapW (d : ℕ) (q : Circuit × ℕ) : GraphCode × ℕ :=
  bif wcsOKN d q.1 then
    (wGraph q.2 (nfOf d q.1) q.1.n (nfOf d q.1).length (2 ^ d) (nfRows (nfOf d q.1)) (2 ^ d),
      wcsKW (nfOf d q.1).length q.2 (2 ^ d))
  else (noGraph, 1)

/-! ### Correctness -/

/-- The facts about the normal form at a budget, when the check passes: the circuit is well formed,
of weft at most one and depth at most `d`; the normal form has at most `2 ^ (2 ^ d)` clauses of at
most `2 ^ d` leaves, its large gates have rows of at most `2 ^ d` literals and at most `nfRows`
rows, and all its variables are inputs; it computes the output. -/
theorem wcsOKN_factsW (d : ℕ) (C : Circuit) (h : wcsOKN d C = true) :
    C.WellFormed ∧ C.weft ≤ 1 ∧ C.depth ≤ d ∧ (nfOf d C).length ≤ 2 ^ (2 ^ d) ∧
      (∀ cl ∈ nfOf d C, cl.length ≤ 2 ^ d) ∧ (∀ cl ∈ nfOf d C, ∀ z ∈ cl, z.g.width ≤ 2 ^ d) ∧
      (∀ cl ∈ nfOf d C, ∀ z ∈ cl, (z.isBig = false → z.l.v < C.n) ∧
        ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < C.n) ∧
      ∀ x : Fin C.n → Bool,
        cnfEval (fun a => (List.ofFn x).getD a false) (nfOf d C) = C.output x := by
  obtain ⟨hw, hflag⟩ := (wcsOKN_eq_true d C).1 h
  have hp : outProf d C = ((outProf d C).1, true) := pair_of_flag hflag
  obtain ⟨hweft, hdepth⟩ := outProf_facts hw hp
  obtain ⟨p, hp2, hok, hval⟩ := prof_output d C hw.1 ((Circuit.wellFormed_iff C).1 hw).2 hweft hdepth
  have hpq : (outProf d C).1 = p := (Prod.mk.inj (hp.symm.trans hp2)).1
  have hnf : nfOf d C = p.cnf := by rw [nfOf, hpq]
  obtain ⟨-, hgood, -, hbelow⟩ := hok
  obtain ⟨hlen, -, hclen, hwidth⟩ := hgood
  refine ⟨hw, hweft, hdepth, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnf]
    exact hlen
  · rw [hnf]
    intro cl hcl
    exact hclen cl (List.mem_append_left _ hcl)
  · rw [hnf]
    exact hwidth.1
  · rw [hnf]
    intro cl hcl z hz
    obtain ⟨h1, h2⟩ := hbelow.1 cl hcl z hz
    exact ⟨fun hb => h1.resolve_left (Bool.eq_false_iff.1 hb), h2⟩
  · intro x
    rw [hnf]
    show Prof.eval (fun a => (List.ofFn x).getD a false) p = C.output x
    have hagr := Prof.agrees_of_below hbelow (fun j => (C.values (List.ofFn x)).getD j false)
      (fun a => (List.ofFn x).getD a false)
      (fun v hv => Circuit.values_prefix C _ (by simpa using hv))
    rw [← hagr]
    exact hval x

/-- **Correctness of the map.** For every `d`, the circuit is a yes-instance of weighted
satisfiability at depth `d` iff its Clique instance is. -/
theorem wcsMapW_correct (d : ℕ) (q : Circuit × ℕ) :
    (wcs d).Yes q ↔ clique.Yes (wcsMapW d q) := by
  obtain ⟨C, k⟩ := q
  by_cases h : wcsOKN d C = true
  · obtain ⟨hw, hweft, hdepth, -, hcl, hwidth, hbelow, hval⟩ := wcsOKN_factsW d C h
    have step1 : (wcs d).Yes (C, k) ↔
        ∃ x : Fin C.n → Bool, (univ.filter fun i => x i = true).card = k ∧
          cnfEval (fun a => (List.ofFn x).getD a false) (nfOf d C) = true := by
      constructor
      · rintro ⟨-, -, -, x, hx1, hx2⟩
        exact ⟨x, hx1, by rw [hval x]; exact hx2⟩
      · rintro ⟨x, hx1, hx2⟩
        exact ⟨hw, hweft, hdepth, x, hx1, by rw [← hval x]; exact hx2⟩
    simp only [wcsMapW, h, Bool.cond_true, clique, wcsKW]
    rw [step1, wGraph_iff (nfRows_pos (nfOf d C)) (Nat.one_le_pow _ _ (by omega)) hcl
      (fun cl hcl z hz => lits_length_le_nfRows hcl hz) hwidth hbelow]
  · have hfalse : wcsOKN d C = false := Bool.eq_false_iff.2 h
    simp only [wcsMapW, hfalse, Bool.cond_false, wcs]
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

theorem card_WSelR (m W R : ℕ) : Fintype.card (WSelR m W R) ≤ m * W * R := by
  refine le_trans (Fintype.card_le_of_injective
    (fun q : WSelR m W R => (q.i, q.j, q.r)) fun a b h => ?_) ?_
  · obtain ⟨⟨i, j, r⟩, ⟨i1, j1, r1⟩⟩ := a, b
    simp_all
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
    exact le_rfl

theorem card_WCertR (m W R k w n : ℕ) :
    Fintype.card (WCertR m W R k w n) ≤
      m * W * R * (2 * k + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w := by
  refine le_trans (Fintype.card_le_of_injective
    (fun q : WCertR m W R k w n => (q.i, q.j, q.r, q.P, q.U, q.LO, q.HI)) fun a b h => ?_) ?_
  · obtain ⟨⟨i, j, r, P, U, LO, HI⟩, ⟨i1, j1, r1, P1, U1, LO1, HI1⟩⟩ := a, b
    simp_all
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
    exact le_rfl

/-- **The number of vertices of the graph** is at most the number of slots, of selections, and of
certificates. -/
theorem card_WVert_le (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    Fintype.card (WVert k n m W R w cnf) ≤
      k * n + m * W * R +
        m * W * R * (2 * k + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w := by
  have h1 := card_slotR k n
  have h2 : Fintype.card (WSelV m W R cnf) ≤ m * W * R := (card_sub_le _).trans (card_WSelR m W R)
  have h3 : Fintype.card (WCertV m W R k w n cnf) ≤
      m * W * R * (2 * k + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w * (n + 1) ^ w :=
    (card_sub_le _).trans (card_WCertR m W R k w n)
  unfold WVert
  rw [Fintype.card_sum, Fintype.card_sum, Nat.add_assoc]
  exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)

theorem one_le_mul2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.le_trans (le_of_eq (mul_one 1)) (Nat.mul_le_mul ha hb)

theorem one_le_mul3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : 1 ≤ a * b * c :=
  one_le_mul2 (one_le_mul2 ha hb) hc

/-- The size of the clique at the budget `d` is below the bound on the parameter. -/
theorem wcsKW_le (d m k : ℕ) (hm : m ≤ 2 ^ (2 ^ d)) : wcsKW m k (2 ^ d) ≤ wcsParamBoundW d k := by
  unfold wcsKW wcsParamBoundW
  gcongr

/-- **The bound on the parameter of the image.** -/
theorem wcsMapW_param_le (d : ℕ) (q : Circuit × ℕ) :
    (wcsMapW d q).2 ≤ wcsParamBoundW d q.2 := by
  by_cases h : wcsOKN d q.1 = true
  · have hlen := (wcsOKN_factsW d q.1 h).2.2.2.1
    simp only [wcsMapW, h, Bool.cond_true]
    exact wcsKW_le d (nfOf d q.1).length q.2 hlen
  · simp only [wcsMapW, Bool.eq_false_iff.2 h, Bool.cond_false]
    dsimp only [wcsParamBoundW]
    have h1 : 1 ≤ 2 ^ (2 ^ d) * (1 + (2 * q.2 + 1) ^ 2 ^ d) := by
      have h1' := Nat.mul_le_mul (Nat.one_le_pow (2 ^ d) 2 (by omega))
        (Nat.le_add_right 1 ((2 * q.2 + 1) ^ 2 ^ d))
      simpa using h1'
    omega

/-- **The sizes of the images** are bounded by a function of the parameter times a power of the size
of the code. -/
theorem wcsMapW_size_le (d : ℕ) :
    FPTBound (wcs d).toParameterized fun q => clique.size (wcsMapW d q) := by
  obtain ⟨C0, e0, hC0⟩ := polyIn_csize_profsAt d
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 ^ d := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ (2 ^ d) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = csize (Prof.dflt, false) + 5 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ k : ℕ, G k = (M + 1) * (w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w)) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨fun k => 4 * ((k + 1) * G k), e0 + 3 * w + 1, fun q => ?_⟩
  obtain ⟨C, k⟩ := q
  -- the constants
  have hP1 : 1 ≤ 1 + (2 * k + 1) ^ w := Nat.le_add_right _ _
  have hG1 : 1 ≤ G k := by
    rw [hG k]
    exact one_le_mul3 (a := M + 1) (b := w + 1) (c := (C0 + c + 1) * (1 + (2 * k + 1) ^ w))
      (by omega) (by omega) (one_le_mul2 (a := C0 + c + 1) (b := 1 + (2 * k + 1) ^ w) (by omega) hP1)
  -- four bounds by the function of the parameter
  have hA1 : k ≤ (k + 1) * G k := by
    have h1 := Nat.mul_le_mul_left k hG1
    rw [mul_one] at h1
    have h2 : (k + 1) * G k = k * G k + G k := by rw [Nat.add_mul, one_mul]
    omega
  have hB1 : M * w * (C0 + c) ≤ (M + 1) * (w + 1) * (C0 + c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hB2 : (M + 1) * (w + 1) * (C0 + c + 1) ≤ G k := by
    rw [hG k]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hB3 : G k ≤ (k + 1) * G k := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have hA2 : M * w * (C0 + c) ≤ (k + 1) * G k := le_trans (le_trans hB1 hB2) hB3
  have hA3 : M * w * (C0 + c) * (1 + (2 * k + 1) ^ w) ≤ (k + 1) * G k := by
    calc M * w * (C0 + c) * (1 + (2 * k + 1) ^ w) ≤
        ((M + 1) * (w + 1) * (C0 + c + 1)) * (1 + (2 * k + 1) ^ w) := Nat.mul_le_mul_right _ hB1
      _ = (M + 1) * (w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w)) := by ring
      _ = G k := (hG k).symm
      _ ≤ (k + 1) * G k := hB3
  have hA4 : k + M * (1 + (2 * k + 1) ^ w) ≤ (k + 1) * G k := by
    have h2a : 1 + (2 * k + 1) ^ w ≤ (w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w)) := by
      have h2a' : 1 * (1 * (1 + (2 * k + 1) ^ w)) ≤
          (w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (le_refl _))
      simpa using h2a'
    have h2b : M * (1 + (2 * k + 1) ^ w) ≤ G k := by
      rw [hG k]
      calc M * (1 + (2 * k + 1) ^ w) ≤ (M + 1) * (1 + (2 * k + 1) ^ w) :=
            Nat.mul_le_mul_right _ (by omega : M ≤ M + 1)
        _ ≤ (M + 1) * ((w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w))) :=
            Nat.mul_le_mul_left _ h2a
        _ = (M + 1) * (w + 1) * ((C0 + c + 1) * (1 + (2 * k + 1) ^ w)) := by ring
    have h1 := Nat.mul_le_mul_left k hG1
    rw [mul_one] at h1
    have h3 : (k + 1) * G k = k * G k + G k := by rw [Nat.add_mul, one_mul]
    omega
  -- the data of the instance
  by_cases h : wcsOKN d C = true
  · obtain ⟨-, -, -, hlen, -, -, -, -⟩ := wcsOKN_factsW d C h
    have hlenM : (nfOf d C).length ≤ M := by rw [hM]; exact hlen
    have hcard := wGraph_m k (nfOf d C) C.n (nfOf d C).length (2 ^ d) (nfRows (nfOf d C)) (2 ^ d)
    have hcardle := card_WVert_le k C.n (nfOf d C).length w (nfRows (nfOf d C)) w (nfOf d C)
    -- the bound on the rows
    have hR : nfRows (nfOf d C) ≤ C0 * (csize (C, k) + 1) ^ e0 + c := by
      have h1 := nfRows_le (nfOf d C)
      have h2 := csize_nfOf_le d C
      have h3 : csize (profsAt d C) ≤ C0 * (csize C + 1) ^ e0 := hC0 C
      have h4 : csize C + 1 ≤ csize (C, k) + 1 := by
        have h5 := csize_fst_le (C, k)
        rw [show (C, k).1 = C from rfl] at h5
        omega
      have h6 := Nat.pow_le_pow_left h4 e0
      have h7 : C0 * (csize C + 1) ^ e0 ≤ C0 * (csize (C, k) + 1) ^ e0 := Nat.mul_le_mul_left _ h6
      rw [hc]
      omega
    -- the powers
    have hS1 : 1 ≤ csize (C, k) + 1 := Nat.succ_pos _
    have hSe0 : (csize (C, k) + 1) ^ e0 ≤ (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
      Nat.pow_le_pow_right hS1 (by omega)
    have hSe : (csize (C, k) + 1) ^ (e0 + 3 * w) ≤ (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
      Nat.pow_le_pow_right hS1 (by omega)
    have hS1' : csize (C, k) + 1 ≤ (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
      have h2 := Nat.pow_le_pow_right hS1 (by omega : 1 ≤ e0 + 3 * w + 1)
      rw [pow_one] at h2
      exact h2
    have hn : C.n + 1 ≤ csize (C, k) + 1 := by
      have h5 := csize_fst_le (C, k)
      rw [show (C, k).1 = C from rfl] at h5
      have h6 := n_le_csize C
      omega
    -- the four terms
    have e1 : k * C.n ≤ (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
      have h1 : k * C.n ≤ k * (csize (C, k) + 1) := Nat.mul_le_mul (le_refl _) (by omega)
      have h2 : k * (csize (C, k) + 1) ≤ (k + 1) * G k * (csize (C, k) + 1) :=
        Nat.mul_le_mul hA1 (le_refl _)
      have h3 : (k + 1) * G k * (csize (C, k) + 1) ≤
          (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
        Nat.mul_le_mul_left _ hS1'
      exact le_trans (le_trans h1 h2) h3
    have e2 : (nfOf d C).length * w * nfRows (nfOf d C) ≤
        (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
      have h1 : (nfOf d C).length * w * nfRows (nfOf d C) ≤
          M * w * (C0 * (csize (C, k) + 1) ^ e0 + c) :=
        Nat.mul_le_mul (Nat.mul_le_mul hlenM (le_refl _)) hR
      have h2 : C0 * (csize (C, k) + 1) ^ e0 + c ≤ (C0 + c) * (csize (C, k) + 1) ^ e0 := by
        have h2a : c ≤ c * (csize (C, k) + 1) ^ e0 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
        nlinarith
      have h3 : M * w * (C0 * (csize (C, k) + 1) ^ e0 + c) ≤
          M * w * ((C0 + c) * (csize (C, k) + 1) ^ e0) :=
        Nat.mul_le_mul_left _ h2
      have h4 : M * w * ((C0 + c) * (csize (C, k) + 1) ^ e0) =
          M * w * (C0 + c) * (csize (C, k) + 1) ^ e0 := by ring
      have h5 : M * w * (C0 + c) * (csize (C, k) + 1) ^ e0 ≤
          (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
        le_trans (Nat.mul_le_mul_right _ hA2) (Nat.mul_le_mul_left _ hSe0)
      rw [h4] at h3
      exact le_trans (le_trans h1 h3) h5
    have e3 : (nfOf d C).length * w * nfRows (nfOf d C) * (2 * k + 1) ^ w *
          (C.n + 1) ^ w * (C.n + 1) ^ w * (C.n + 1) ^ w ≤
        (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
      have h1 : (nfOf d C).length * w * nfRows (nfOf d C) ≤
          M * w * (C0 + c) * (csize (C, k) + 1) ^ e0 := by
        have h1a : (nfOf d C).length * w * nfRows (nfOf d C) ≤
            M * w * (C0 * (csize (C, k) + 1) ^ e0 + c) :=
          Nat.mul_le_mul (Nat.mul_le_mul hlenM (le_refl _)) hR
        have h1b : C0 * (csize (C, k) + 1) ^ e0 + c ≤ (C0 + c) * (csize (C, k) + 1) ^ e0 := by
          have h2a : c ≤ c * (csize (C, k) + 1) ^ e0 :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
          nlinarith
        have h1c : M * w * (C0 * (csize (C, k) + 1) ^ e0 + c) ≤
            M * w * ((C0 + c) * (csize (C, k) + 1) ^ e0) :=
          Nat.mul_le_mul_left _ h1b
        have h1d : M * w * ((C0 + c) * (csize (C, k) + 1) ^ e0) =
            M * w * (C0 + c) * (csize (C, k) + 1) ^ e0 := by ring
        rw [h1d] at h1c
        exact le_trans h1a h1c
      have h2 : (C.n + 1) ^ w * (C.n + 1) ^ w * (C.n + 1) ^ w ≤
          (csize (C, k) + 1) ^ (3 * w) := by
        have h2a : (C.n + 1) ^ w ≤ (csize (C, k) + 1) ^ w := Nat.pow_le_pow_left hn w
        have h2b := Nat.mul_le_mul (Nat.mul_le_mul h2a h2a) h2a
        have h2c : (csize (C, k) + 1) ^ w * (csize (C, k) + 1) ^ w * (csize (C, k) + 1) ^ w =
            (csize (C, k) + 1) ^ (3 * w) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [h2c] at h2b
        exact h2b
      have h3 : (nfOf d C).length * w * nfRows (nfOf d C) * (2 * k + 1) ^ w *
          (C.n + 1) ^ w * (C.n + 1) ^ w * (C.n + 1) ^ w ≤
          (M * w * (C0 + c) * (csize (C, k) + 1) ^ e0) * (1 + (2 * k + 1) ^ w) *
            (csize (C, k) + 1) ^ (3 * w) := by
          calc (nfOf d C).length * w * nfRows (nfOf d C) * (2 * k + 1) ^ w *
              (C.n + 1) ^ w * (C.n + 1) ^ w * (C.n + 1) ^ w =
              (((nfOf d C).length * w * nfRows (nfOf d C)) * (2 * k + 1) ^ w) *
                ((C.n + 1) ^ w * (C.n + 1) ^ w * (C.n + 1) ^ w) := by ring
            _ ≤ ((M * w * (C0 + c) * (csize (C, k) + 1) ^ e0) * (1 + (2 * k + 1) ^ w)) *
                (csize (C, k) + 1) ^ (3 * w) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) h2
      have h4 : (M * w * (C0 + c) * (csize (C, k) + 1) ^ e0) * (1 + (2 * k + 1) ^ w) *
            (csize (C, k) + 1) ^ (3 * w) ≤
          (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
        have h4a : (M * w * (C0 + c) * (csize (C, k) + 1) ^ e0) * (1 + (2 * k + 1) ^ w) *
            (csize (C, k) + 1) ^ (3 * w) =
            (M * w * (C0 + c) * (1 + (2 * k + 1) ^ w)) *
              ((csize (C, k) + 1) ^ e0 * (csize (C, k) + 1) ^ (3 * w)) := by ring
        have h4b : (csize (C, k) + 1) ^ e0 * (csize (C, k) + 1) ^ (3 * w) =
            (csize (C, k) + 1) ^ (e0 + 3 * w) := by rw [← pow_add]
        rw [h4a, h4b]
        calc (M * w * (C0 + c) * (1 + (2 * k + 1) ^ w)) * (csize (C, k) + 1) ^ (e0 + 3 * w)
            ≤ (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w) :=
              Nat.mul_le_mul hA3 (le_refl _)
          _ ≤ (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
              Nat.mul_le_mul_left _ hSe
      exact le_trans h3 h4
    have e4 : wcsKW (nfOf d C).length k w ≤ (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := by
      have h1 := wcsKW_le d (nfOf d C).length k hlen
      rw [wcsParamBoundW, ← hM, ← hw] at h1
      have h2 : (k + 1) * G k ≤ (k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
      exact le_trans (le_trans h1 hA4) h2
    -- the goal
    simp only [wcsMapW, h, Bool.cond_true, clique, wcs]
    rw [hcard, ← hw]
    have hgoal : 4 * ((k + 1) * G k) * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) =
        4 * ((k + 1) * G k * (csize (C, k) + 1) ^ (e0 + 3 * w + 1)) := by ring
    rw [hgoal]
    omega
  · simp only [wcsMapW, Bool.eq_false_iff.2 h, Bool.cond_false, clique, wcs]
    show noGraph.m + 1 ≤ _
    rw [show noGraph.m = 0 from rfl]
    have h1 : 1 ≤ (k + 1) * G k := by
      have h1' : 1 * 1 ≤ (k + 1) * G k := Nat.mul_le_mul (Nat.succ_pos k) hG1
      simpa using h1'
    have h2 : 1 ≤ 4 * ((k + 1) * G k) := by
      have h2' : 1 * 1 ≤ 4 * ((k + 1) * G k) := Nat.mul_le_mul (Nat.succ_pos 3) h1
      simpa using h2'
    have h3 : 1 ≤ (csize (C, k) + 1) ^ (e0 + 3 * w + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h4 : 1 * 1 ≤ 4 * ((k + 1) * G k) * (csize (C, k) + 1) ^ (e0 + 3 * w + 1) :=
      Nat.mul_le_mul h2 h3
    simp only [one_mul] at h4
    omega


/-! ### The reduction, given the running time of the map -/

/-- **The reduction from the circuits of depth `d` to Clique** in every cost model, given that its
map is computable in FPT time. -/
def wcsReductionOfW (M : CostModel) (d : ℕ)
    (hmap : FPTComputable M (wcs d).toParameterized (wcsMapW d)) : FPTReduction M (wcs d) clique where
  map := wcsMapW d
  correct := wcsMapW_correct d
  computable := hmap
  paramBound := wcsParamBoundW d
  param_le := wcsMapW_param_le d
  size_le := wcsMapW_size_le d

/-- **Clique is W[1]-hard as soon as the map is computable in FPT time at every budget**: then
every circuit problem reduces to Clique. -/
theorem w1Hard_clique_of_mapsW (M : CostModel)
    (hmap : ∀ d, FPTComputable M (wcs d).toParameterized (wcsMapW d)) : W1Hard M clique := by
  rw [w1Hard_iff]
  intro d
  exact ⟨wcsReductionOfW M d (hmap d)⟩

end Param

end HasseTreedepth
