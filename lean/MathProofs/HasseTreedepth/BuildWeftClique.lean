import MathProofs.HasseTreedepth.WeftReduction

/-!
# The reduction from depth-two circuits to Clique in polynomial time

The map of `WeftReduction.lean`, from a circuit and a weight to the Clique instance of the narrow
normal form, is computed in polynomial time in every cost model, so it is computable in FPT time.
The cost model gains nothing here beyond the fold law of `Parameterized.lean`: every step is a
consequence of the closure lemmas of `Programs.lean` and of lemmas added in this file.

* **Fields.** The fields of the coded structures (circuits, gates, literals, large gates, leaves,
  profiles, graph codes and descriptors) are read from the codes in polynomial time, and the
  structures are built in polynomial time from their fields.
* **The largest number of inputs** `maxIn C` is a fold of `max` over the gates (`pt_maxIn`).
* **Sizes.** The sizes of the operations on profiles are bounded: the size of the profile of a gate
  is at most four times the square of eight more than the sum of the sizes of the profiles of its
  inputs (`csize_profGate`).
* **The profiles of all the nodes.** `profsAt d C` lists the profile of every node at the budget
  `d`: the inputs are literals, the gates have no profile at budget zero, and each further budget
  applies `profNodeAt` to every node with the profiles at the smaller budget. `profsAt_getD` shows
  that the entry for a node is its profile under `prof`, and `polyIn_csize_profsAt` that the list
  has size polynomial in the size of the circuit.
* **Running time.** The operations on profiles (`profGate`, the negation, conjunction,
  disjunction and large gates), the profile of a gate, of a node, the profiles at every budget
  (`pts_profsAt`) and the profile of the output (`pts_outProf`) are computed in polynomial time.
* **The graph.** The vertices are described by eight numbers (`NDesc`); `ndescL` lists the
  descriptors of the slots, of the valid selections, certificates and gaps from ranges of
  numbers, in the order of the enumeration (`map_numD_toList`), and the code of the graph is the
  matrix of `adjD` on that list (`toData_wcGraph`). The validity of a vertex and the adjacency of
  two descriptors are decided in polynomial time, so is the list of descriptors, and so is the
  graph (`pts_graph`).
* **The map.** `wcsOKN`, `nfOf`, `nfR` and `wcsK` are computed in polynomial time, and so is the
  map `wcsMap d` for every budget `d` (`pts_wcsMap`). Hence `fptComputable_wcsMap d`, the
  reduction `wcsReduction M hd` from the circuits of depth at most two to Clique in every cost
  model, without the hypothesis on the running time, and `w1Hard_clique_of_three`: Clique is
  W[1]-hard as soon as every circuit problem of depth at least three reduces to it.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The fields of the coded structures -/

section Fields

variable {M : CostModel}

/-- The data of a circuit is read from its code. -/
theorem Circuit.toData' : PTS M Circuit.toData := PTS.ident.recode fun _ => rfl

theorem Circuit.n' : PTS M fun C : Circuit => C.n := Circuit.toData'.fst'

theorem Circuit.gates' : PTS M fun C : Circuit => C.gates := Circuit.toData'.snd'

theorem GateKind.toNat' : PTS M GateKind.toNat := PTS.ident.recode fun _ => rfl

/-- The data of a gate is read from its code. -/
theorem Gate.toData' : PTS M Gate.toData := PTS.ident.recode fun _ => rfl

theorem Gate.kindToNat' : PTS M fun g : Gate => g.kind.toNat := Gate.toData'.fst'.comp GateKind.toNat'

theorem Gate.ins' : PTS M fun g : Gate => g.ins := Gate.toData'.snd'

theorem Lit.toData' : PTS M Lit.toData := PTS.ident.recode fun _ => rfl

theorem Lit.v' : PTS M fun l : Lit => l.v := Lit.toData'.fst'

theorem Lit.pos' : PTS M fun l : Lit => l.pos := Lit.toData'.snd'

theorem Big.toData' : PTS M Big.toData := PTS.ident.recode fun _ => rfl

theorem Big.pos' : PTS M fun b : Big => b.pos := Big.toData'.fst'

theorem Big.lits' : PTS M fun b : Big => b.lits := Big.toData'.snd'

theorem Leaf.toData' : PTS M Leaf.toData := PTS.ident.recode fun _ => rfl

theorem Leaf.isBig' : PTS M fun z : Leaf => z.isBig := Leaf.toData'.fst'

theorem Leaf.l' : PTS M fun z : Leaf => z.l := Leaf.toData'.snd'.fst'

theorem Leaf.g' : PTS M fun z : Leaf => z.g := Leaf.toData'.snd'.snd'

theorem Prof.toData' : PTS M Prof.toData := PTS.ident.recode fun _ => rfl

theorem Prof.cnf' : PTS M fun p : Prof => p.cnf := Prof.toData'.fst'.fst'

theorem Prof.dnf' : PTS M fun p : Prof => p.dnf := Prof.toData'.fst'.snd'

theorem Prof.pure' : PTS M fun p : Prof => p.pure := Prof.toData'.snd'

theorem GraphCode.toData' : PTS M GraphCode.toData := PTS.ident.recode fun _ => rfl

theorem NDesc.toData' : PTS M NDesc.toData := PTS.ident.recode fun _ => rfl

theorem NDesc.tag' : PTS M fun a : NDesc => a.tag := NDesc.toData'.fst'

theorem NDesc.c1' : PTS M fun a : NDesc => a.c1 := NDesc.toData'.snd'.fst'

theorem NDesc.c2' : PTS M fun a : NDesc => a.c2 := NDesc.toData'.snd'.snd'.fst'

theorem NDesc.c3' : PTS M fun a : NDesc => a.c3 := NDesc.toData'.snd'.snd'.snd'.fst'

theorem NDesc.c4' : PTS M fun a : NDesc => a.c4 := NDesc.toData'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c5' : PTS M fun a : NDesc => a.c5 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c6' : PTS M fun a : NDesc => a.c6 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c7' : PTS M fun a : NDesc => a.c7 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.snd'.snd'

end Fields

macro_rules | `(tactic| pts_ext) => `(tactic| apply Circuit.n')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Circuit.gates')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Gate.kindToNat')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Gate.ins')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Lit.v')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Lit.pos')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Big.pos')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Big.lits')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.isBig')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.l')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.g')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.cnf')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.dnf')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.pure')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.tag')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c1')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c2')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c3')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c4')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c5')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c6')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c7')

/-! ### The largest number of inputs -/

section MaxIn

variable {M : CostModel}

/-- The maximum of a list of numbers, from the left and from the right. -/
theorem List.foldl_max_eq (a : ℕ) : ∀ (l : List ℕ), l.foldl max a = max a (l.foldr max 0)
  | [] => by simp
  | b :: l => by
    simp only [List.foldl_cons, List.foldr_cons, List.foldl_max_eq (max a b) l, max_assoc, max_comm b]

theorem List.foldr_max_eq_foldl (l : List ℕ) : l.foldr max 0 = l.foldl max 0 := by
  rw [List.foldl_max_eq, Nat.zero_max]

/-- Folding the maximum of a mapped list. -/
theorem List.foldl_max_map (f : Gate → ℕ) : ∀ (l : List Gate) (acc : ℕ),
    l.foldl (fun acc g => max acc (f g)) acc = (l.map f).foldl max acc
  | [], _ => rfl
  | g :: l, acc => by simp only [List.foldl_cons, List.map_cons, List.foldl_max_map f l]

/-- `maxIn` as a fold from the left. -/
theorem maxIn_eq_foldl (C : Circuit) :
    maxIn C = C.gates.foldl (fun acc g => max acc g.ins.length) 0 := by
  unfold maxIn
  rw [List.foldr_max_eq_foldl, ← List.foldl_max_map]

theorem pts_max : PTS M fun q : ℕ × ℕ => max q.1 q.2 :=
  (PTS.cond' (PTS.le' PTS.fst PTS.snd) PTS.snd PTS.fst).of_eq fun q => by
    rw [Nat.max_def]
    by_cases h : q.1 ≤ q.2 <;> simp [h]

/-- The size of a gate of a circuit is below the size of the circuit. -/
theorem csize_gate_le (C : Circuit) {g : Gate} (hg : g ∈ C.gates) : csize g ≤ csize C := by
  have h1 : csize g ≤ csize C.gates := csize_le_of_mem hg
  have h2 : csize C.gates ≤ csize (Circuit.toData C) := csize_snd_le (Circuit.toData C)
  exact h1.trans h2

theorem csize_gate_le' (C : Circuit) {i : ℕ} (hi : i < C.gates.length) :
    csize (C.gates.getD i Gate.dflt) ≤ csize C :=
  csize_gate_le C (List.mem_of_getD C.gates Gate.dflt hi)

theorem csize_ins_le (g : Gate) : g.ins.length ≤ csize g := by
  have h1 := length_le_csize g.ins
  have h2 : csize g.ins ≤ csize (Gate.toData g) := csize_snd_le (Gate.toData g)
  exact h1.trans h2

/-- The number of inputs of a gate of a circuit is below the size of the circuit. -/
theorem ins_length_le_csize (C : Circuit) {g : Gate} (hg : g ∈ C.gates) :
    g.ins.length ≤ csize C := (csize_ins_le g).trans (csize_gate_le C hg)

/-- **The largest number of inputs of a gate is computed in polynomial time.** -/
theorem pt_maxIn : PT M maxIn := by
  have hpair : PTS M fun q : Circuit × ℕ × Gate => (q.2.1, q.2.2.ins.length) :=
    PTS.snd.fst'.pair (PTS.length' (PTS.snd.snd'.comp Gate.ins'))
  obtain ⟨t, ht, htp⟩ := (hpair.comp pts_max).1
  obtain ⟨C', e, htp'⟩ := htp
  have hf : PT M fun q : Circuit × List Gate => q.2.foldl (fun acc g => max acc g.ins.length) 0 := by
    refine PT.foldl (P := fun q acc => acc ≤ csize q.2)
      (B := fun q => C' * (3 * csize q + 4) ^ e) 0 ht
      (fun q => ⟨Nat.zero_le _, fun g hg acc hacc => max_le hacc ?_⟩) ?_ ?_
    · exact (csize_ins_le g).trans (csize_le_of_mem hg)
    · intro q g hg acc hacc
      refine (htp' (q.1, acc, g)).trans ?_
      have h2 : csize g ≤ csize q.2 := csize_le_of_mem hg
      show C' * (csize (q.1, acc, g) + 1) ^ e ≤ C' * (3 * csize q + 4) ^ e
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e)
      rw [csize_prod, csize_prod, csize_prod, csize_nat]
      omega
    · exact PolyIn.of_poly ((PolyBounded.const C').mul
        ((((PolyBounded.const 3).mul PolyBounded.id).add (PolyBounded.const 4)).pow e)) fun _ => le_rfl
  have hcg : PTS M fun C : Circuit => (C, C.gates) := PTS.ident.pair Circuit.gates'
  exact (hcg.1.comp hf hcg.2).of_eq maxIn_eq_foldl

end MaxIn

/-! ### The sizes of codes -/

section Sizes

theorem csize_bool' (b : Bool) : csize b = b.toNat + 1 := rfl

theorem csize_true : csize (true : Bool) = 2 := rfl

theorem csize_false : csize (false : Bool) = 1 := rfl

theorem csize_lit' (v : ℕ) (p : Bool) : csize (⟨v, p⟩ : Lit) = v + 1 + (p.toNat + 1) + 1 := by
  show csize (Lit.toData ⟨v, p⟩) = _
  rw [Lit.toData, csize_prod, csize_bool', csize_nat]

theorem csize_big' (p : Bool) (lits : List (List Lit)) :
    csize (⟨p, lits⟩ : Big) = (p.toNat + 1) + csize lits + 1 := by
  show csize (Big.toData ⟨p, lits⟩) = _
  rw [Big.toData, csize_prod, csize_bool']

theorem csize_leaf' (b : Bool) (l : Lit) (g : Big) :
    csize (⟨b, l, g⟩ : Leaf) = (b.toNat + 1) + csize l + csize g + 2 := by
  show csize (Leaf.toData ⟨b, l, g⟩) = _
  simp only [Leaf.toData, csize_prod, csize_bool']
  omega

theorem csize_prof' (cnf dnf : List (List Leaf)) (p : Bool) :
    csize (⟨cnf, dnf, p⟩ : Prof) = csize cnf + csize dnf + (p.toNat + 1) + 2 := by
  show csize (Prof.toData ⟨cnf, dnf, p⟩) = _
  simp only [Prof.toData, csize_prod, csize_bool']
  omega

theorem csize_dflt : csize (Prof.dflt) = 6 := by
  show csize (⟨[], [], true⟩ : Prof) = 6
  rw [csize_prof']
  simp

theorem csize_leafDflt : csize (Leaf.dflt) = 11 := by
  show csize (⟨false, ⟨0, true⟩, ⟨true, []⟩⟩ : Leaf) = 11
  rw [csize_leaf', csize_lit', csize_big']
  simp

/-- The size of a code is at least one. -/
theorem csize_pos {α : Type} [Code α] (a : α) : 1 ≤ csize a := one_le_csize a

/-- The sum of the sizes of the elements of a list is below the size of the list. -/
theorem csize_sum_le {α : Type} [Code α] (l : List α) : (l.map csize).sum + l.length ≤ csize l := by
  rw [csize_list]; omega

/-- The sum of the sizes of the elements of a list is below the size of the list. -/
theorem sum_le_csize {α : Type} [Code α] (l : List α) : (l.map csize).sum ≤ csize l := by
  have := csize_sum_le l
  omega

/-- The entry of a list at an index, or the default: its size is below the sum of the sizes of the
list and of the default. -/
theorem csize_getD_sum {α : Type} [Code α] (l : List α) (i : ℕ) (d : α) :
    csize (l.getD i d) ≤ (l.map csize).sum + csize d := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem l d h]
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := csize)
      (List.getElem_mem h))).trans (Nat.le_add_right _ _)
  · rw [List.getD_eq_default d (by omega)]
    exact Nat.le_add_left _ _

/-- The sum of a constant. -/
theorem sum_map_one {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show 1 + (l.map fun _ => 1).sum = l.length + 1
    rw [ih]
    omega

theorem sum_map_const {α : Type} (l : List α) (u : ℕ) : (l.map fun _ => u).sum = l.length * u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show u + (l.map fun _ => u).sum = (l.length + 1) * u
    rw [ih, add_mul, one_mul]
    omega

/-- A list is at most as long as the sum of the sizes of its elements. -/
theorem length_le_sum_csize {α : Type} [Code α] (l : List α) : l.length ≤ (l.map csize).sum := by
  rw [← sum_map_one]
  exact List.sum_le_sum fun a _ => csize_pos a

/-- The sums of two functions add. -/
theorem sum_map_add {α : Type} (l : List α) (u v : α → ℕ) :
    (l.map fun a => u a + v a).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show u a + v a + (l.map fun a => u a + v a).sum = _
    rw [ih]
    show u a + v a + ((l.map u).sum + (l.map v).sum) = u a + (l.map u).sum + (v a + (l.map v).sum)
    omega

/-- A constant factor leaves a sum. -/
theorem sum_map_mul {α : Type} (l : List α) (c : ℕ) (u : α → ℕ) :
    (l.map fun a => c * u a).sum = c * (l.map u).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show c * u a + (l.map fun a => c * u a).sum = _
    rw [ih]
    show c * u a + c * (l.map u).sum = c * (u a + (l.map u).sum)
    rw [Nat.mul_add]

/-- Pointwise bounds give a bound of a sum. -/
theorem sum_le_of {α : Type} (l : List α) {u : ℕ} (v : α → ℕ) (h : ∀ a ∈ l, v a ≤ u) :
    (l.map v).sum ≤ l.length * u := by
  refine (List.sum_le_sum fun a ha => h a ha).trans ?_
  rw [sum_map_const]

/-- Mapping with functions that do not increase the size. -/
theorem csize_map_le {α β : Type} [Code α] [Code β] {f : α → β} {l : List α}
    (h : ∀ a ∈ l, csize (f a) ≤ csize a) : csize (l.map f) ≤ csize l := by
  rw [csize_list, csize_list, List.length_map, List.map_map]
  show (l.map (fun a => csize (f a))).sum + l.length + 1 ≤ _
  have hs : (l.map (fun a => csize (f a))).sum ≤ (l.map csize).sum :=
    List.sum_le_sum fun a ha => h a ha
  omega

/-- Mapping with functions that keep the size. -/
theorem csize_map_eq {α β : Type} [Code α] [Code β] {f : α → β} {l : List α}
    (h : ∀ a ∈ l, csize (f a) = csize a) : csize (l.map f) = csize l := by
  rw [csize_list, csize_list, List.length_map, List.map_map]
  show (l.map (fun a => csize (f a))).sum + l.length + 1 = _
  rw [show l.map (fun a => csize (f a)) = l.map csize from List.map_congr_left fun a ha => h a ha]

/-- Mapping with functions that increase the size by a factor and an additive term. -/
theorem csize_map_le_mul_add {α β : Type} [Code α] [Code β] {f : α → β} {l : List α} {c d : ℕ}
    (hc : 1 ≤ c) (h : ∀ a ∈ l, csize (f a) ≤ c * csize a + d) :
    csize (l.map f) ≤ (c + d) * csize l + 1 := by
  conv_lhs => rw [csize_list, List.length_map, List.map_map]
  show (l.map (fun a => csize (f a))).sum + l.length + 1 ≤ _
  have hs : (l.map (fun a => csize (f a))).sum ≤ (l.map (fun a => c * csize a + d)).sum :=
    List.sum_le_sum fun a ha => h a ha
  rw [sum_map_affine] at hs
  have hlen : l.length ≤ csize l := length_le_csize l
  have hsum : (l.map csize).sum + l.length ≤ csize l := csize_sum_le l
  have hA : c * ((l.map csize).sum + l.length) ≤ c * csize l := Nat.mul_le_mul_left c hsum
  have hB : d * l.length ≤ d * csize l := Nat.mul_le_mul_left d hlen
  have hC : (0 : ℕ) ≤ (c - 1) * l.length := Nat.zero_le _
  nlinarith

/-- The size of a row of a product of lists. -/
theorem csize_map_pair_le {α β : Type} [Code α] [Code β] (a : α) (l₂ : List β) :
    csize (l₂.map fun b => (a, b)) ≤ csize l₂ * csize a + (2 * csize l₂ + 1) := by
  rw [csize_list, List.length_map, List.map_map]
  show (l₂.map (fun b => csize (a, b))).sum + l₂.length + 1 ≤ _
  have h2 : (l₂.map fun b => csize (a, b)).sum = (csize a + 1) * l₂.length + (l₂.map csize).sum := by
    have hm : l₂.map (fun b => csize (a, b)) = l₂.map (fun b => 1 * csize b + (csize a + 1)) :=
      List.map_congr_left fun b _ => by rw [csize_prod]; ring
    rw [hm, sum_map_affine, one_mul]
    ring
  rw [h2]
  have h3 := csize_sum_le l₂
  have h4 := length_le_csize l₂
  calc (csize a + 1) * l₂.length + (l₂.map csize).sum + l₂.length + 1
      = (csize a + 1) * l₂.length + ((l₂.map csize).sum + l₂.length) + 1 := by ring
    _ ≤ (csize a + 1) * csize l₂ + csize l₂ + 1 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h4) h3) le_rfl
    _ = (csize l₂ * csize a + csize l₂) + csize l₂ + 1 := by ring
    _ ≤ csize l₂ * csize a + (2 * csize l₂ + 1) := by omega

/-- The size of a product of lists. -/
theorem csize_product_le {α β : Type} [Code α] [Code β] (l₁ : List α) (l₂ : List β) :
    csize (l₁ ×ˢ l₂) ≤ 2 * (csize l₁ + 1) * (csize l₂ + 1) + 1 := by
  rw [List.product_eq_flatMap]
  refine le_trans (csize_flatten_le _) ?_
  rw [csize_list, List.map_map', List.length_map]
  have hs : (l₁.map fun a => csize (l₂.map fun b => (a, b))).sum ≤
      csize l₂ * (l₁.map csize).sum + (2 * csize l₂ + 1) * l₁.length := by
    refine le_trans (List.sum_le_sum fun a ha => csize_map_pair_le a l₂) ?_
    rw [sum_map_affine]
  have h5 := csize_sum_le l₁
  have h6 := length_le_csize l₁
  calc (l₁.map fun a => csize (l₂.map fun b => (a, b))).sum + l₁.length + 1
      ≤ csize l₂ * (l₁.map csize).sum + (2 * csize l₂ + 1) * l₁.length + l₁.length + 1 :=
        Nat.add_le_add (Nat.add_le_add_right hs _) le_rfl
    _ = (csize l₂ * (l₁.map csize).sum + csize l₂ * l₁.length) +
        (csize l₂ + 1) * l₁.length + l₁.length + 1 := by ring
    _ ≤ csize l₂ * csize l₁ + (csize l₂ + 1) * csize l₁ + csize l₁ + 1 := by
        nlinarith [Nat.mul_le_mul_left (csize l₂) h5, Nat.mul_le_mul_left (csize l₂ + 1) h6]
    _ ≤ 2 * (csize l₁ + 1) * (csize l₂ + 1) + 1 := by
        nlinarith [Nat.zero_le (csize l₁ * csize l₂)]

/-- The size of a concatenation of clauses. -/
theorem csize_joinLists_le (c d : List (List Leaf)) :
    csize (joinLists c d) ≤ 2 * (csize c + 1) * (csize d + 1) + 1 := by
  refine le_trans (csize_map_le fun z _ => ?_) (csize_product_le c d)
  rw [csize_prod]
  have h := csize_append z.1 z.2
  omega

end Sizes

/-! ### The sizes of the operations on profiles -/

section ProfSizes

theorem csize_litP (l : Lit) : csize (Prof.litP l) = 2 * csize l + 26 := by
  show csize (⟨[[⟨false, l, ⟨true, []⟩⟩]], [[⟨false, l, ⟨true, []⟩⟩]], true⟩ : Prof) = _
  simp only [csize_prof', csize_cons, csize_nil, Bool.toNat_true, Bool.toNat_false, csize_leaf',
    csize_big']
  omega

theorem csize_lit_neg (l : Lit) : csize (Lit.neg l) ≤ csize l + 1 := by
  cases l with
  | mk v p =>
    cases p <;> simp only [Lit.neg, csize_lit', Bool.not_true, Bool.not_false, Bool.toNat_true,
      Bool.toNat_false] <;> omega

theorem csize_map_lit_neg (l : List Lit) : csize (l.map Lit.neg) ≤ 2 * csize l + 1 :=
  csize_map_le_mul_add (c := 1) (d := 1) (by omega) fun a _ => by simpa using csize_lit_neg a

theorem csize_big_dual (b : Big) : csize (Big.dual b) ≤ 5 * csize b + 4 := by
  obtain ⟨p, lits⟩ := b
  rw [Big.dual, csize_big', csize_big']
  have h1 : csize (lits.map fun l => l.map Lit.neg) ≤ (4 + 1) * csize lits + 1 :=
    csize_map_le_mul_add (c := 4) (d := 1) (by omega) fun l _ =>
      (csize_map_lit_neg l).trans (by have := csize_pos l; omega)
  have hb : ((!p).toNat + 1) ≤ 2 := Nat.succ_le_succ (Bool.toNat_le _)
  nlinarith

theorem csize_leaf_neg (z : Leaf) : csize (Leaf.neg z) ≤ 5 * csize z + 7 := by
  obtain ⟨b, l, g⟩ := z
  rw [Leaf.neg, csize_leaf', csize_leaf']
  have h1 := csize_lit_neg l
  have h2 := csize_big_dual g
  nlinarith

/-- The clauses and the terms of a profile are below its size. -/
theorem csize_cnf_le (p : Prof) : csize p.cnf ≤ csize p := by
  obtain ⟨cnf, dnf, b⟩ := p
  simp only [csize_prof']
  omega

theorem csize_dnf_le (p : Prof) : csize p.dnf ≤ csize p := by
  obtain ⟨cnf, dnf, b⟩ := p
  simp only [csize_prof']
  omega

/-- The size of a clause of negated leaves. -/
theorem csize_map_leaf_neg (cl : List Leaf) : csize (cl.map Leaf.neg) ≤ 12 * csize cl + 1 :=
  csize_map_le_mul_add (c := 5) (d := 7) (by omega) fun z _ => csize_leaf_neg z

/-- The size of a list of clauses of negated leaves. -/
theorem csize_map_neg (L : List (List Leaf)) (c : ℕ) (hL : csize L ≤ c) :
    csize (L.map fun cl => cl.map Leaf.neg) ≤ 13 * c + 1 := by
  have h2 : csize (L.map fun cl => cl.map Leaf.neg) ≤ (12 + 1) * csize L + 1 :=
    csize_map_le_mul_add (c := 12) (d := 1) (by omega) fun cl _ => csize_map_leaf_neg cl
  have hm : (12 + 1) * csize L ≤ (12 + 1) * c := Nat.mul_le_mul_left _ hL
  omega

/-- The size of the negation of a profile. -/
theorem csize_negP (p : Prof) : csize (Prof.negP p) ≤ 26 * csize p + 4 := by
  obtain ⟨cnf, dnf, b⟩ := p
  simp only [Prof.negP, csize_prof']
  have h1 := csize_map_neg cnf (csize cnf) le_rfl
  have h2 := csize_map_neg dnf (csize dnf) le_rfl
  have hb : (b.toNat + 1) ≤ 2 := Nat.succ_le_succ (Bool.toNat_le _)
  omega

/-- The size of the conjunction of two profiles. -/
theorem csize_andP (p q : Prof) :
    csize (Prof.andP p q) ≤ 2 * (csize p + 1) * (csize q + 1) + csize p + csize q + 6 := by
  show csize (⟨p.cnf ++ q.cnf, joinLists p.dnf q.dnf, p.pure && q.pure⟩ : Prof) ≤ _
  rw [csize_prof']
  have ha := csize_append p.cnf q.cnf
  have h1 := csize_cnf_le p
  have h2 := csize_cnf_le q
  have h3 := csize_dnf_le p
  have h4 := csize_dnf_le q
  have hj := csize_joinLists_le p.dnf q.dnf
  have hm : (csize p.dnf + 1) * (csize q.dnf + 1) ≤ (csize p + 1) * (csize q + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb : (p.pure && q.pure).toNat ≤ 1 := Bool.toNat_le _
  nlinarith [hj, hm]

/-- The size of the disjunction of two profiles. -/
theorem csize_orP (p q : Prof) :
    csize (Prof.orP p q) ≤ 2 * (csize p + 1) * (csize q + 1) + csize p + csize q + 6 := by
  show csize (⟨joinLists p.cnf q.cnf, p.dnf ++ q.dnf, p.pure && q.pure⟩ : Prof) ≤ _
  rw [csize_prof']
  have ha := csize_append p.dnf q.dnf
  have h1 := csize_cnf_le p
  have h2 := csize_cnf_le q
  have h3 := csize_dnf_le p
  have h4 := csize_dnf_le q
  have hj := csize_joinLists_le p.cnf q.cnf
  have hm : (csize p.cnf + 1) * (csize q.cnf + 1) ≤ (csize p + 1) * (csize q + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb : (p.pure && q.pure).toNat ≤ 1 := Bool.toNat_le _
  nlinarith [hj, hm]

/-- The size of the profile of a large gate. -/
theorem csize_bigP (b : Big) : csize (Prof.bigP b) = 2 * csize b + 27 := by
  show csize (⟨[[⟨true, ⟨0, true⟩, b⟩]], [[⟨true, ⟨0, true⟩, b⟩]], false⟩ : Prof) = _
  simp only [csize_prof', csize_cons, csize_nil, Bool.toNat_true, Bool.toNat_false, csize_leaf',
    csize_lit']
  omega

theorem csize_lit_le (z : Leaf) : csize z.l ≤ csize z := by
  obtain ⟨b, l, g⟩ := z
  simp only [csize_leaf']
  omega

/-- The size of the literals of a clause. -/
theorem csize_map_leafL (cl : List Leaf) : csize (cl.map Leaf.l) ≤ csize cl :=
  csize_map_le fun z _ => csize_lit_le z

/-- The size of the literals of a list of clauses. -/
theorem csize_map_leafL' (L : List (List Leaf)) :
    csize (L.map fun cl => cl.map Leaf.l) ≤ csize L :=
  csize_map_le fun cl _ => csize_map_leafL cl

/-- The size of a large gate: the clauses, or the terms, of its inputs as rows of literals. -/
theorem csize_bigGate (pos : Bool) (ps : List Prof) (cnf : Prof → List (List Leaf))
    (hcnf : ∀ q ∈ ps, csize (cnf q) ≤ csize q) :
    csize (⟨pos, ps.flatMap fun q => (cnf q).map fun cl => cl.map Leaf.l⟩ : Big) ≤
      2 * ((ps.map csize).sum + 2) := by
  rw [csize_big', List.flatMap_def]
  have hf := csize_flatten_le (ps.map fun q => (cnf q).map fun cl => cl.map Leaf.l)
  have hs : csize (ps.map fun q => (cnf q).map fun cl => cl.map Leaf.l) ≤ csize ps :=
    csize_map_le fun q hq => (csize_map_leafL' (cnf q)).trans (hcnf q hq)
  have hlen : ps.length ≤ (ps.map csize).sum := length_le_sum_csize ps
  have hsum : csize ps = (ps.map csize).sum + ps.length + 1 := csize_list ps
  have hb : (pos.toNat + 1) ≤ 2 := Nat.succ_le_succ (Bool.toNat_le _)
  omega

/-- The size of a large `and` gate. -/
theorem csize_bigAnd (ps : List Prof) : csize (Prof.bigAnd ps) ≤ 2 * ((ps.map csize).sum + 2) :=
  csize_bigGate true ps Prof.cnf fun q _ => csize_cnf_le q

/-- The size of a large `or` gate. -/
theorem csize_bigOr (ps : List Prof) : csize (Prof.bigOr ps) ≤ 2 * ((ps.map csize).sum + 2) :=
  csize_bigGate false ps Prof.dnf fun q _ => csize_dnf_le q

/-- The size of the profile of a gate: at most four times the square of eight more than the
sum of the sizes of the profiles of its inputs. -/
theorem csize_profGate (g : Gate) (ps : List Prof) :
    csize (profGate g ps).1 ≤ 4 * ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) := by
  unfold profGate
  have hS : (0 : ℕ) ≤ (ps.map csize).sum * (ps.map csize).sum := Nat.zero_le _
  have hdflt : csize (Prof.dflt) ≤ 4 * ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) := by
    rw [csize_dflt]
    nlinarith [hS, Nat.zero_le ((ps.map csize).sum)]
  have hget : ∀ i : ℕ, csize (ps.getD i Prof.dflt) ≤ (ps.map csize).sum + 6 :=
    fun i => (csize_getD_sum ps i Prof.dflt).trans (by rw [csize_dflt])
  have hneg : ∀ i : ℕ, csize (Prof.negP (ps.getD i Prof.dflt)) ≤
      4 * ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) := by
    intro i
    have h1 := csize_negP (ps.getD i Prof.dflt)
    have t1 := hget i
    nlinarith [hS, Nat.zero_le ((ps.map csize).sum)]
  have htwo : ∀ i j : ℕ,
      csize (Prof.andP (ps.getD i Prof.dflt) (ps.getD j Prof.dflt)) ≤
          4 * ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) ∧
      csize (Prof.orP (ps.getD i Prof.dflt) (ps.getD j Prof.dflt)) ≤
        4 * ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) := by
    intro i j
    have h1 := csize_andP (ps.getD i Prof.dflt) (ps.getD j Prof.dflt)
    have h2 := csize_orP (ps.getD i Prof.dflt) (ps.getD j Prof.dflt)
    have t1 := hget i
    have t2 := hget j
    have hm : (csize (ps.getD i Prof.dflt) + 1) * (csize (ps.getD j Prof.dflt) + 1) ≤
        ((ps.map csize).sum + 7) * ((ps.map csize).sum + 7) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨?_, ?_⟩ <;> nlinarith [hS]
  split_ifs <;> dsimp only
  all_goals first
    | exact hdflt
    | exact hneg 0
    | (have := hget 0; nlinarith)
    | exact (htwo 0 1).1
    | exact (htwo 0 1).2
    | (rw [csize_bigP]; have h1 := csize_bigAnd ps; nlinarith [hS, Nat.zero_le ((ps.map csize).sum)])
    | (rw [csize_bigP]; have h1 := csize_bigOr ps; nlinarith [hS, Nat.zero_le ((ps.map csize).sum)])

end ProfSizes




/-! ### The profiles of the nodes at every budget -/

section Profs

/-- The size of a profile with its flag. -/
theorem csize_pair_le (p : Prof) (b : Bool) : csize (p, b) ≤ csize p + 3 := by
  have hb := csize_bool_le b
  rw [csize_prod]
  omega

/-- The size of a list built from a range, from a bound on its entries. -/
theorem csize_map_range_le {β : Type} [Code β] (N : ℕ) (f : ℕ → β) {B : ℕ}
    (h : ∀ v, v < N → csize (f v) ≤ B) : csize ((List.range N).map f) ≤ (csize N + 1) * (B + 1) := by
  rw [csize_list, List.length_map, List.length_range, List.map_map]
  show ((List.range N).map (fun v => csize (f v))).sum + N + 1 ≤ _
  have hs : ((List.range N).map (fun v => csize (f v))).sum ≤ N * B :=
    (sum_le_of _ (fun v => csize (f v)) fun v hv => h v (List.mem_range.1 hv)).trans
      (by rw [List.length_range])
  have hn : N ≤ csize N := by rw [csize_nat]; omega
  calc ((List.range N).map (fun v => csize (f v))).sum + N + 1
      ≤ N * B + N + 1 := by omega
    _ ≤ (csize N + 1) * (B + 1) := by nlinarith [Nat.zero_le (csize N * B)]

/-- The default gate fails the check. -/
theorem gateOK_dflt (n i : ℕ) : gateOK n i Gate.dflt = false := by
  simp [gateOK, Gate.dflt]

/-- At budget zero, a gate has no profile. -/
theorem prof_zero_gate (C : Circuit) {v : ℕ} (h : ¬ v < C.n) : prof 0 C v = (Prof.dflt, false) := by
  simp [prof, h]

/-- Beyond its nodes, a circuit has no profile. -/
theorem prof_of_ge (d : ℕ) (C : Circuit) {v : ℕ} (hv : ¬ v < C.n + C.gates.length) :
    prof d C v = (Prof.dflt, false) := by
  have hvn : ¬ v < C.n := by omega
  cases d with
  | zero => simp [prof, hvn]
  | succ d =>
    rw [prof_succ_gate d C hvn]
    have hg : C.gates.getD (v - C.n) Gate.dflt = Gate.dflt :=
      List.getD_eq_default Gate.dflt (by omega)
    rw [hg, gateOK_dflt]
    simp

/-- The profile of the gate `i` at the next budget, from the profiles `st` of all the nodes at
the current budget: the profile of the gate as `prof` computes it. -/
def gateProf (C : Circuit) (st : List (Prof × Bool)) (i : ℕ) : Prof × Bool :=
  let g := C.gates.getD i Gate.dflt
  let r := profGate g (g.ins.map fun j => (st.getD j (Prof.dflt, false)).1)
  if gateOK C.n i g then
    (r.1, (g.ins.map fun j => (st.getD j (Prof.dflt, false)).2).all id && r.2)
  else (Prof.dflt, false)

/-- The profile of the node `v` at the next budget: a literal for an input, the profile of the
gate otherwise. -/
def profNodeAt (C : Circuit) (st : List (Prof × Bool)) (v : ℕ) : Prof × Bool :=
  if v < C.n then (Prof.litP ⟨v, true⟩, true) else gateProf C st (v - C.n)

/-- **The profiles of all the nodes at the budget `d`**: at budget zero the inputs are literals
and the gates have no profile; at the next budget each node has the profile of `profNodeAt` with
the profiles at the smaller budget. -/
def profsAt : ℕ → Circuit → List (Prof × Bool)
  | 0, C => (List.range (C.n + C.gates.length)).map fun v =>
      if v < C.n then (Prof.litP ⟨v, true⟩, true) else (Prof.dflt, false)
  | d + 1, C => (List.range (C.n + C.gates.length)).map (profNodeAt C (profsAt d C))

theorem profsAt_zero (C : Circuit) :
    profsAt 0 C = (List.range (C.n + C.gates.length)).map fun v =>
      if v < C.n then (Prof.litP ⟨v, true⟩, true) else (Prof.dflt, false) := rfl

theorem profsAt_succ (d : ℕ) (C : Circuit) :
    profsAt (d + 1) C = (List.range (C.n + C.gates.length)).map (profNodeAt C (profsAt d C)) := rfl

theorem profsAt_length (d : ℕ) (C : Circuit) :
    (profsAt d C).length = C.n + C.gates.length := by
  cases d with
  | zero => rw [profsAt_zero, List.length_map, List.length_range]
  | succ d => rw [profsAt_succ, List.length_map, List.length_range]

/-- **The profiles are those of `prof`**: the entry for the node `v` at the budget `d` is the
profile of `v`, and so is the default. -/
theorem profsAt_getD : ∀ (d : ℕ) (C : Circuit) (v : ℕ),
    (profsAt d C).getD v (Prof.dflt, false) = prof d C v := by
  intro d
  induction d with
  | zero =>
    intro C v
    rw [profsAt_zero]
    have hl : ((List.range (C.n + C.gates.length)).map fun v =>
        if v < C.n then (Prof.litP ⟨v, true⟩, true) else (Prof.dflt, false)).length =
        C.n + C.gates.length := by rw [List.length_map, List.length_range]
    by_cases hv : v < C.n + C.gates.length
    · rw [List.getD_of_lt (by rw [hl]; exact hv), List.getElem_map, List.getElem_range]
      by_cases hvn : v < C.n
      · rw [ite_eq_left hvn, prof_zero_input C hvn]
      · rw [ite_eq_right hvn, prof_zero_gate C hvn]
    · rw [List.getD_eq_default (Prof.dflt, false) (by rw [hl]; omega)]
      exact (prof_of_ge 0 C hv).symm
  | succ d ih =>
    intro C v
    rw [profsAt_succ]
    have hl : ((List.range (C.n + C.gates.length)).map (profNodeAt C (profsAt d C))).length =
        C.n + C.gates.length := by rw [List.length_map, List.length_range]
    by_cases hv : v < C.n + C.gates.length
    · rw [List.getD_of_lt (by rw [hl]; exact hv), List.getElem_map, List.getElem_range]
      by_cases hvn : v < C.n
      · rw [profNodeAt, ite_eq_left hvn]
        exact (prof_succ_input d C hvn).symm
      · rw [profNodeAt, ite_eq_right hvn, prof_succ_gate d C hvn]
        simp only [gateProf]
        by_cases hg : gateOK C.n (v - C.n) (C.gates.getD (v - C.n) Gate.dflt) = true
        · rw [ite_eq_left hg, ite_eq_left hg]
          have hmap : (C.gates.getD (v - C.n) Gate.dflt).ins.map
              (fun j => ((profsAt d C).getD j (Prof.dflt, false)).1) =
              (C.gates.getD (v - C.n) Gate.dflt).ins.map (fun j => (prof d C j).1) :=
            List.map_congr_left fun j _ => by rw [ih C j]
          have hmap2 : (C.gates.getD (v - C.n) Gate.dflt).ins.map
              (fun j => ((profsAt d C).getD j (Prof.dflt, false)).2) =
              (C.gates.getD (v - C.n) Gate.dflt).ins.map (fun j => (prof d C j).2) :=
            List.map_congr_left fun j _ => by rw [ih C j]
          rw [hmap, hmap2]
        · rw [ite_eq_right hg, ite_eq_right hg]
    · rw [List.getD_eq_default (Prof.dflt, false) (by rw [hl]; omega)]
      exact (prof_of_ge (d + 1) C hv).symm

/-- The profile of the output node, read from the profiles of all the nodes. -/
theorem outProf_eq (d : ℕ) (C : Circuit) :
    outProf d C = (profsAt d C).getD (C.n + C.gates.length - 1) (Prof.dflt, false) :=
  (profsAt_getD d C _).symm

end Profs

/-! ### The sizes of the profiles at every budget -/

section ProfSize

/-- The size of the default gate. -/
theorem csize_gateDflt : csize (Gate.dflt) = 3 := by
  show csize (Gate.toData ⟨.and, []⟩) = 3
  rw [Gate.toData, csize_prod, csize_nil]
  rfl

/-- The gates of a circuit are below its size. -/
theorem csize_gates_le (C : Circuit) : csize C.gates ≤ csize C :=
  csize_snd_le (Circuit.toData C)

/-- The inputs of a gate are below its size. -/
theorem csize_ins_le' (g : Gate) : csize g.ins ≤ csize g :=
  csize_snd_le (Gate.toData g)

/-- The size of a gate of a circuit is below the size of the circuit and of the default. -/
theorem csize_gate_getD_le (C : Circuit) (i : ℕ) :
    csize (C.gates.getD i Gate.dflt) ≤ csize C + csize Gate.dflt :=
  (csize_getD_le _ _ _).trans (by
    have h := csize_gates_le C
    omega)

/-- **The size of the profile of a gate** from the profiles `st` of the nodes: at most four times
the square of nine more than the product of the size of `st` plus twelve and of the size of the
circuit plus twelve. -/
theorem csize_gateProf (C : Circuit) (st : List (Prof × Bool)) (i : ℕ) :
    csize (gateProf C st i) ≤
      4 * (((csize st + 12) * (csize C + 12) + 9) * ((csize st + 12) * (csize C + 12) + 9)) + 3 := by
  simp only [gateProf]
  by_cases hg : gateOK C.n i (C.gates.getD i Gate.dflt) = true
  · rw [ite_eq_left hg]
    refine (csize_pair_le _ _).trans ?_
    set ps := (C.gates.getD i Gate.dflt).ins.map fun j => (st.getD j (Prof.dflt, false)).1 with
      hpsdef
    have h1 := csize_profGate (C.gates.getD i Gate.dflt) ps
    have hS : (ps.map csize).sum ≤ csize ps := sum_le_csize _
    have hps : csize ps ≤ (csize st + 12) * (csize C + 12) + 1 := by
      have h2 : csize ps ≤ (1 + (csize st + 11)) * csize (C.gates.getD i Gate.dflt).ins + 1 :=
        csize_map_le_mul_add (c := 1) (d := csize st + 11) (by omega) fun j _ =>
          (csize_fst_le _).trans ((csize_getD_le st j (Prof.dflt, false)).trans
            (by rw [csize_prod, csize_dflt, csize_false]; omega))
      have hin : csize (C.gates.getD i Gate.dflt).ins ≤ csize C + csize Gate.dflt :=
        (csize_ins_le' _).trans (csize_gate_getD_le C i)
      rw [csize_gateDflt] at hin
      have hm : (csize st + 12) * csize (C.gates.getD i Gate.dflt).ins ≤
          (csize st + 12) * (csize C + 12) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hsq : ((ps.map csize).sum + 8) * ((ps.map csize).sum + 8) ≤
        ((csize st + 12) * (csize C + 12) + 9) * ((csize st + 12) * (csize C + 12) + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · rw [ite_eq_right hg]
    rw [csize_prod, csize_dflt, csize_false]
    have hX : 9 ≤ (csize st + 12) * (csize C + 12) + 9 := Nat.le_add_left 9 _
    have h4 : 4 * (9 * 9) ≤ 4 * (((csize st + 12) * (csize C + 12) + 9) *
        ((csize st + 12) * (csize C + 12) + 9)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hX hX)
    omega

/-- The number of nodes is below the size of the circuit. -/
theorem n_add_gates_le_csize (C : Circuit) : C.n + C.gates.length + 1 ≤ csize C := by
  have h1 := n_le_csize C
  have hg := csize_gates_le C
  have hl := length_le_csize C.gates
  have hsum := csize_list C.gates
  have hc := csize_Circuit C
  omega

/-- The size of a literal profile with its flag, from the size of the circuit and the node. -/
theorem csize_litP_pair_le (v : ℕ) (C : Circuit) (hv : v < C.n) :
    csize (Prof.litP ⟨v, true⟩, true) ≤ 2 * csize C + 37 := by
  refine (csize_pair_le _ _).trans ?_
  have h1 := csize_litP (⟨v, true⟩ : Lit)
  rw [csize_lit', Bool.toNat_true] at h1
  have hvC : v + 1 ≤ csize C := by
    have hn := n_le_csize C
    omega
  omega

/-- **The size of the profiles at the next budget**: the number of nodes times a bound on the
size of an entry. -/
theorem csize_profsAt_succ (d : ℕ) (C : Circuit) :
    csize (profsAt (d + 1) C) ≤ (csize C + 2) *
      (4 * (((csize (profsAt d C) + 12) * (csize C + 12) + 9) *
          ((csize (profsAt d C) + 12) * (csize C + 12) + 9)) + 10) := by
  rw [profsAt_succ]
  refine le_trans (csize_map_range_le _ _ (B :=
    4 * (((csize (profsAt d C) + 12) * (csize C + 12) + 9) *
      ((csize (profsAt d C) + 12) * (csize C + 12) + 9)) + 9) fun v hv => ?_) ?_
  · rw [profNodeAt]
    by_cases hvn : v < C.n
    · rw [ite_eq_left hvn]
      refine le_trans (csize_litP_pair_le v C hvn) ?_
      have hX : 12 * csize C + 153 ≤ (csize (profsAt d C) + 12) * (csize C + 12) + 9 := by
        have hs := csize_pos (profsAt d C)
        have hm : 12 * (csize C + 12) ≤ (csize (profsAt d C) + 12) * (csize C + 12) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hA : (12 * csize C + 153) * ((csize (profsAt d C) + 12) * (csize C + 12) + 9) ≤
          ((csize (profsAt d C) + 12) * (csize C + 12) + 9) *
            ((csize (profsAt d C) + 12) * (csize C + 12) + 9) := Nat.mul_le_mul hX le_rfl
      have hB : (12 * csize C + 153) * 9 ≤ (12 * csize C + 153) *
          ((csize (profsAt d C) + 12) * (csize C + 12) + 9) :=
        Nat.mul_le_mul_left _ (le_trans (by omega) hX)
      nlinarith
    · rw [ite_eq_right hvn]
      exact (csize_gateProf C (profsAt d C) (v - C.n)).trans (by omega)
  · have hn : C.n + C.gates.length + 2 ≤ csize C + 2 := by
      have h := n_add_gates_le_csize C
      omega
    rw [csize_nat]
    exact Nat.mul_le_mul_right _ hn

/-- **The size of the profiles at budget zero.** -/
theorem csize_profsAt_zero (C : Circuit) : csize (profsAt 0 C) ≤ (csize C + 2) * (2 * csize C + 42) := by
  rw [profsAt_zero]
  refine le_trans (csize_map_range_le _ _ (B := 2 * csize C + 41) fun v hv => ?_) ?_
  · by_cases hvn : v < C.n
    · rw [ite_eq_left hvn]
      exact (csize_litP_pair_le v C hvn).trans (by omega)
    · rw [ite_eq_right hvn]
      rw [csize_prod, csize_dflt, csize_false]
      omega
  · have hn : C.n + C.gates.length + 2 ≤ csize C + 2 := by
      have h := n_add_gates_le_csize C
      omega
    rw [csize_nat]
    calc (C.n + C.gates.length + 1 + 1) * (2 * csize C + 41 + 1)
        ≤ (csize C + 2) * (2 * csize C + 41 + 1) := Nat.mul_le_mul_right _ hn
      _ ≤ (csize C + 2) * (2 * csize C + 42) := Nat.mul_le_mul_left _ (by omega)

/-- **The profiles at every budget have size polynomial in the size of the circuit.** -/
theorem polyIn_csize_profsAt (d : ℕ) : PolyIn (fun C : Circuit => csize (profsAt d C)) csize := by
  induction d with
  | zero =>
    exact (PolyIn.mono (PolyIn.mul (PolyIn.add PolyIn.self (PolyIn.const 2))
      (PolyIn.add (PolyIn.mul (PolyIn.const 2) PolyIn.self) (PolyIn.const 42)))
      (fun C => csize_profsAt_zero C))
  | succ d ih =>
    have hX : PolyIn (fun C : Circuit =>
        (csize (profsAt d C) + 12) * (csize C + 12) + 9) csize :=
      PolyIn.add (PolyIn.mul (PolyIn.add ih (PolyIn.const 12))
        (PolyIn.add PolyIn.self (PolyIn.const 12))) (PolyIn.const 9)
    have hsq : PolyIn (fun C : Circuit =>
        ((csize (profsAt d C) + 12) * (csize C + 12) + 9) *
          ((csize (profsAt d C) + 12) * (csize C + 12) + 9)) csize := PolyIn.mul hX hX
    have hB : PolyIn (fun C : Circuit => (csize C + 2) *
        (4 * (((csize (profsAt d C) + 12) * (csize C + 12) + 9) *
            ((csize (profsAt d C) + 12) * (csize C + 12) + 9)) + 10)) csize :=
      PolyIn.mul (PolyIn.add PolyIn.self (PolyIn.const 2))
        (PolyIn.add (PolyIn.mul (PolyIn.const (σ := csize) 4) hsq) (PolyIn.const 10))
    exact hB.mono fun C => csize_profsAt_succ d C

end ProfSize


/-! ### Structures built in polynomial time -/

section Build

variable {M : CostModel}

theorem Lit.neg' : PTS M (Lit.neg) := (Lit.v'.pair (PTS.not' Lit.pos')).recode fun _ => rfl

theorem List.map_litNeg' : PTS M (List.map Lit.neg) := PTS.map' Lit.neg'

theorem List.map_mapLitNeg' : PTS M (List.map (List.map Lit.neg)) := PTS.map' List.map_litNeg'

theorem Big.dual' : PTS M (Big.dual) :=
  ((PTS.not' Big.pos').pair (Big.lits'.comp List.map_mapLitNeg')).recode fun _ => rfl

theorem Leaf.neg' : PTS M (Leaf.neg) :=
  (Leaf.isBig'.pair ((Leaf.l'.comp Lit.neg').pair (Leaf.g'.comp Big.dual'))).recode fun _ => rfl

theorem List.map_leafNeg' : PTS M (List.map Leaf.neg) := PTS.map' Leaf.neg'

theorem List.map_mapLeafNeg' : PTS M (List.map (List.map Leaf.neg)) :=
  PTS.map' List.map_leafNeg'

theorem Leaf.lit' : PTS M (Leaf.lit) :=
  ((PTS.const false).pair (PTS.ident.pair (PTS.const Big.dflt))).recode fun _ => rfl

theorem Leaf.gate' : PTS M (Leaf.gate) :=
  ((PTS.const true).pair ((PTS.const Lit.dflt).pair PTS.ident)).recode fun _ => rfl

theorem Prof.litP' : PTS M (Prof.litP) :=
  (((PTS.cons' (PTS.cons' Leaf.lit' (PTS.const [])) (PTS.const [])).pair
    (PTS.cons' (PTS.cons' Leaf.lit' (PTS.const [])) (PTS.const []))).pair (PTS.const true)).recode
    fun _ => rfl

theorem Prof.bigP' : PTS M (Prof.bigP) :=
  (((PTS.cons' (PTS.cons' Leaf.gate' (PTS.const [])) (PTS.const [])).pair
    (PTS.cons' (PTS.cons' Leaf.gate' (PTS.const [])) (PTS.const []))).pair (PTS.const false)).recode
    fun _ => rfl

/-- The clauses, or the terms, of a profile as rows of literals. -/
theorem Prof.cnfLits' : PTS M fun q : Prof => q.cnf.map (fun cl => cl.map Leaf.l) :=
  PTS.map₂ Prof.cnf' (PTS.map₂ PTS.snd (PTS.snd.comp Leaf.l'))

theorem Prof.dnfLits' : PTS M fun q : Prof => q.dnf.map (fun t => t.map Leaf.l) :=
  PTS.map₂ Prof.dnf' (PTS.map₂ PTS.snd (PTS.snd.comp Leaf.l'))

theorem Prof.bigAnd' : PTS M (Prof.bigAnd) :=
  ((PTS.const true).pair ((PTS.map' Prof.cnfLits').comp PTS.flatten)).recode fun ps => by
    simp only [Prof.bigAnd]
    rw [List.flatMap_def]
    rfl

theorem Prof.bigOr' : PTS M (Prof.bigOr) :=
  ((PTS.const false).pair ((PTS.map' Prof.dnfLits').comp PTS.flatten)).recode fun ps => by
    simp only [Prof.bigOr]
    rw [List.flatMap_def]
    rfl

theorem Prof.negP' : PTS M (Prof.negP) :=
  (((Prof.dnf'.comp List.map_mapLeafNeg').pair (Prof.cnf'.comp List.map_mapLeafNeg')).pair
    Prof.pure').recode fun _ => rfl

theorem Prof.andP' : PTS M fun q : Prof × Prof => Prof.andP q.1 q.2 := by
  refine ((((PTS.fst.comp Prof.cnf').append' (PTS.snd.comp Prof.cnf')).pair
    (((PTS.fst.comp Prof.dnf').product' (PTS.snd.comp Prof.dnf')).comp
      (PTS.map' PTS.append))).pair
    ((PTS.fst.comp Prof.pure').and' (PTS.snd.comp Prof.pure'))).recode fun q => ?_
  simp only [Prof.andP, joinLists]
  rfl

theorem Prof.orP' : PTS M fun q : Prof × Prof => Prof.orP q.1 q.2 := by
  refine ((((PTS.fst.comp Prof.cnf').product' (PTS.snd.comp Prof.cnf')).comp
      (PTS.map' PTS.append)).pair
    ((PTS.fst.comp Prof.dnf').append' (PTS.snd.comp Prof.dnf'))).pair
    ((PTS.fst.comp Prof.pure').and' (PTS.snd.comp Prof.pure')) |>.recode fun q => ?_
  simp only [Prof.orP, joinLists]
  rfl

end Build

/-! ### The conjunction of a mapped list -/

theorem List.all_map_id {α : Type} (l : List α) (p : α → Bool) :
    l.all p = (l.map p).all id := by
  rw [List.all_map, Function.id_comp]

/-- The conjunction of the values of a polynomial-time function on a list, with an environment. -/
theorem PTS.allMap {M : CostModel} {γ : Type} [Code γ] {α : Type} [Code α] {p : γ → α → Bool}
    (hp : PTS M fun q : γ × α => p q.1 q.2) : PTS M fun q : γ × List α => q.2.all (p q.1) :=
  ((PTS.map hp).comp PTS.all).of_eq fun q => List.all_map_id q.2 (p q.1)

/-! ### The profile of a gate in polynomial time -/

section GateTime

variable {M : CostModel}

theorem pts_pureAll : PTS M fun ps : List Prof => ps.all Prof.pure :=
  ((PTS.const ()).pair PTS.ident).comp
    (PTS.allMap (p := fun (_ : Unit) => Prof.pure) (PTS.snd.comp Prof.pure'))

/-- The size of the profile of a gate is polynomial in the sizes of the gate and of the profiles
of its inputs. -/
theorem sizePoly_profGate : SizePoly fun q : Gate × List Prof => profGate q.1 q.2 := by
  have hsum : PolyIn (fun q : Gate × List Prof => (q.2.map csize).sum) csize :=
    PolyIn.self.mono fun q => (sum_le_csize q.2).trans (csize_snd_le q)
  have hS : PolyIn (fun q : Gate × List Prof => ((q.2.map csize).sum + 8) *
      ((q.2.map csize).sum + 8)) csize :=
    PolyIn.mul (PolyIn.add hsum (PolyIn.const 8)) (PolyIn.add hsum (PolyIn.const 8))
  obtain ⟨C, e, hC⟩ := hS
  refine ⟨4 * C + 3, e, fun q => ?_⟩
  have h1 := csize_profGate q.1 q.2
  rw [Nat.mul_assoc] at h1
  have h1' : csize (profGate q.1 q.2).1 ≤
      4 * (((q.2.map csize).sum + 8) * ((q.2.map csize).sum + 8)) := h1
  have h2 : csize (profGate q.1 q.2) ≤
      4 * (((q.2.map csize).sum + 8) * ((q.2.map csize).sum + 8)) + 3 :=
    (csize_pair_le (profGate q.1 q.2).1 (profGate q.1 q.2).2).trans (by omega)
  have h3 := hC q
  have hX : 1 ≤ (csize q + 1) ^ e := one_le_succ_pow _ _
  calc csize (profGate q.1 q.2)
      ≤ 4 * (((q.2.map csize).sum + 8) * ((q.2.map csize).sum + 8)) + 3 := h2
    _ ≤ 4 * (C * (csize q + 1) ^ e) + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
    _ ≤ (4 * C + 3) * (csize q + 1) ^ e := by nlinarith

/-- **The profile of a gate is computed in polynomial time.** -/
theorem pts_profGate : PTS M fun q : Gate × List Prof => profGate q.1 q.2 := by
  have hk : PTS M fun q : Gate × List Prof => q.1.kind.toNat := PTS.fst.comp Gate.kindToNat'
  have hlen (n : ℕ) : PT M fun q : Gate × List Prof => decide (q.2.length = n) :=
    PTS.beq (PTS.length' PTS.snd) (PTS.const n)
  have hkind (n : ℕ) : PT M fun q : Gate × List Prof => decide (q.1.kind.toNat = n) :=
    PTS.beq hk (PTS.const n)
  have hget (i : ℕ) : PTS M fun q : Gate × List Prof => q.2.getD i Prof.dflt :=
    PTS.getD' PTS.snd (PTS.const i) Prof.dflt
  have hp : PTS M fun q : Gate × List Prof => q.2.all Prof.pure := PTS.snd.comp pts_pureAll
  have hpure : PT M fun q : Gate × List Prof => decide (q.2.all Prof.pure = true) :=
    hp.1.of_eq fun q => Bool.decide_eq_true
  have hdflt : PTS M fun q : Gate × List Prof => (Prof.dflt, false) :=
    (PTS.const Prof.dflt).pair (PTS.const false)
  have hneg : PTS M fun q : Gate × List Prof => (Prof.negP (q.2.getD 0 Prof.dflt), true) :=
    ((hget 0).comp Prof.negP').pair (PTS.const true)
  have hone : PTS M fun q : Gate × List Prof => (q.2.getD 0 Prof.dflt, true) :=
    (hget 0).pair (PTS.const true)
  have htwo : PTS M fun q : Gate × List Prof => (q.2.getD 0 Prof.dflt, q.2.getD 1 Prof.dflt) :=
    (hget 0).pair (hget 1)
  have hand : PTS M fun q : Gate × List Prof =>
      (Prof.andP (q.2.getD 0 Prof.dflt) (q.2.getD 1 Prof.dflt), true) :=
    (htwo.comp Prof.andP').pair (PTS.const true)
  have hor : PTS M fun q : Gate × List Prof =>
      (Prof.orP (q.2.getD 0 Prof.dflt) (q.2.getD 1 Prof.dflt), true) :=
    (htwo.comp Prof.orP').pair (PTS.const true)
  have hbig0 : PTS M fun q : Gate × List Prof => Prof.bigAnd q.2 := PTS.snd.comp Prof.bigAnd'
  have hbig1 : PTS M fun q : Gate × List Prof => Prof.bigOr q.2 := PTS.snd.comp Prof.bigOr'
  have hbig : PTS M fun q : Gate × List Prof =>
      (Prof.bigP (if q.1.kind.toNat = 0 then Prof.bigAnd q.2 else Prof.bigOr q.2), true) :=
    ((PTS.ite (c := fun q : Gate × List Prof => q.1.kind.toNat = 0) (hkind 0) hbig0 hbig1).comp
      Prof.bigP').pair (PTS.const true)
  unfold profGate
  refine PTS.ite (c := fun q : Gate × List Prof => q.1.kind.toNat = 2) (hkind 2) ?_ ?_
  · refine PTS.ite (c := fun q : Gate × List Prof => q.2.length = 1) (hlen 1) ?_ hdflt
    exact hneg.of_eq fun q => rfl
  · refine PTS.ite (c := fun q : Gate × List Prof => q.2.length = 1) (hlen 1) ?_ ?_
    · exact hone.of_eq fun q => rfl
    · refine PTS.ite (c := fun q : Gate × List Prof => q.2.length = 2) (hlen 2) ?_ ?_
      · refine PTS.ite (c := fun q : Gate × List Prof => q.1.kind.toNat = 0) (hkind 0) ?_ ?_
        · exact hand.of_eq fun q => rfl
        · exact hor.of_eq fun q => rfl
      · refine PTS.ite (c := fun q : Gate × List Prof => 2 < q.2.length)
          (PTS.lt (PTS.const 2) (PTS.length' PTS.snd)) ?_ hdflt
        · refine PTS.ite (c := fun q : Gate × List Prof => q.2.all Prof.pure = true) hpure ?_ hdflt
          exact hbig.of_eq fun q => rfl

/-- **The check of a gate is computed in polynomial time.** -/
theorem pts_gateOK : PTS M fun q : ℕ × ℕ × Gate => gateOK q.1 q.2.1 q.2.2 := by
  have hins : PTS M fun q : ℕ × ℕ × Gate => q.2.2.ins := PTS.snd.snd'.comp Gate.ins'
  have hshape : PTS M fun q : ℕ × ℕ × Gate => ((q.1, q.2.1), q.2.2.ins) :=
    (PTS.fst.pair PTS.snd.fst').pair hins
  have hlt : PTS M fun q : (ℕ × ℕ) × ℕ => decide (q.2 < q.1.1 + q.1.2) :=
    PTS.lt' PTS.snd (PTS.add PTS.fst.fst' PTS.fst.snd')
  have hall : PTS M fun q : (ℕ × ℕ) × List ℕ => q.2.all fun j => decide (j < q.1.1 + q.1.2) :=
    PTS.allMap (p := fun (n : ℕ × ℕ) (j : ℕ) => decide (j < n.1 + n.2)) hlt
  have h1 : PTS M fun q : ℕ × ℕ × Gate => q.2.2.ins.all fun j => decide (j < q.1 + q.2.1) :=
    hshape.comp hall
  have h2 : PTS M fun q : ℕ × ℕ × Gate => decide (0 < q.2.2.ins.length) :=
    PTS.lt' (PTS.const 0) (PTS.length' hins)
  have hk : PTS M fun q : ℕ × ℕ × Gate => q.2.2.kind.toNat := PTS.snd.snd'.comp Gate.kindToNat'
  have h3 : PTS M fun q : ℕ × ℕ × Gate =>
      decide (q.2.2.kind.toNat = 2 → q.2.2.ins.length = 1) :=
    ((PTS.not' (PTS.eq' hk (PTS.const 2))).or' (PTS.eq' (PTS.length' hins) (PTS.const 1))).of_eq
      fun q => decide_imp' _ _
  exact ((h1.and' h2).and' h3).of_eq fun q => by
    unfold gateOK
    congr 2
    by_cases hp : q.2.2.kind.toNat = 2 <;> by_cases hq : q.2.2.ins.length = 1 <;> simp [hp, hq]

/-- **The profile of a gate at the next budget is computed in polynomial time.** -/
theorem pts_gateProf :
    PTS M fun q : Circuit × List (Prof × Bool) × ℕ => gateProf q.1 q.2.1 q.2.2 := by
  have hC : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.1 := PTS.fst
  have hst : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.2.1 := PTS.snd.fst'
  have hi : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.2.2 := PTS.snd.snd'
  have hg : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      List.getD q.1.gates q.2.2 Gate.dflt := PTS.getD' (hC.comp Circuit.gates') hi Gate.dflt
  have hins : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      Gate.ins (List.getD q.1.gates q.2.2 Gate.dflt) := hg.comp Gate.ins'
  have hget : PTS M fun q : (Circuit × List (Prof × Bool) × ℕ) × ℕ =>
      List.getD q.1.2.1 q.2 (Prof.dflt, false) :=
    PTS.getD' (PTS.fst.snd'.fst') PTS.snd (Prof.dflt, false)
  have hps : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      List.map (fun j => (List.getD q.2.1 j (Prof.dflt, false)).1)
        (Gate.ins (List.getD q.1.gates q.2.2 Gate.dflt)) := PTS.map₂ hins hget.fst'
  have hflags : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      (List.map (fun j => (List.getD q.2.1 j (Prof.dflt, false)).2)
        (Gate.ins (List.getD q.1.gates q.2.2 Gate.dflt))).all id :=
    (PTS.map₂ hins hget.snd').comp PTS.all
  have hr : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      profGate (List.getD q.1.gates q.2.2 Gate.dflt)
        (List.map (fun j => (List.getD q.2.1 j (Prof.dflt, false)).1)
          (Gate.ins (List.getD q.1.gates q.2.2 Gate.dflt))) := (hg.pair hps).comp pts_profGate
  have hok : PTS M fun q : Circuit × List (Prof × Bool) × ℕ =>
      gateOK q.1.n q.2.2 (List.getD q.1.gates q.2.2 Gate.dflt) :=
    ((hC.comp Circuit.n').pair (hi.pair hg)).comp pts_gateOK
  have hdflt : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => (Prof.dflt, false) :=
    (PTS.const Prof.dflt).pair (PTS.const false)
  refine (PTS.ite (c := fun q : Circuit × List (Prof × Bool) × ℕ =>
      gateOK q.1.n q.2.2 (List.getD q.1.gates q.2.2 Gate.dflt) = true)
    (hok.1.of_eq fun q => Bool.decide_eq_true) (hr.fst'.pair (hflags.and' hr.snd')) hdflt).of_eq
      fun q => ?_
  simp only [gateProf]

/-- **The profile of a node at the next budget is computed in polynomial time.** -/
theorem pts_profNodeAt :
    PTS M fun q : Circuit × List (Prof × Bool) × ℕ => profNodeAt q.1 q.2.1 q.2.2 := by
  have hC : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.1 := PTS.fst
  have hst : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.2.1 := PTS.snd.fst'
  have hi : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => q.2.2 := PTS.snd.snd'
  have hlit : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => (⟨q.2.2, true⟩ : Lit) :=
    (hi.pair (PTS.const true)).recode fun _ => rfl
  have hl : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => (Prof.litP ⟨q.2.2, true⟩, true) :=
    (hlit.comp Prof.litP').pair (PTS.const true)
  have hdflt : PTS M fun q : Circuit × List (Prof × Bool) × ℕ => (Prof.dflt, false) :=
    (PTS.const Prof.dflt).pair (PTS.const false)
  exact (PTS.ite (c := fun q : Circuit × List (Prof × Bool) × ℕ => q.2.2 < q.1.n)
    (PTS.lt hi (hC.comp Circuit.n')) hl
    ((hC.pair (hst.pair (hi.sub (hC.comp Circuit.n')))).comp pts_gateProf)).of_eq fun q => by
      simp only [profNodeAt]

/-- **The profiles at every budget are computed in polynomial time.** -/
theorem pts_profsAt (d : ℕ) : PTS M (profsAt d) := by
  induction d with
  | zero =>
    have hlit : PTS M fun q : Circuit × ℕ => (⟨q.2, true⟩ : Lit) :=
      (PTS.snd.pair (PTS.const true)).recode fun _ => rfl
    have hl : PTS M fun q : Circuit × ℕ => (Prof.litP ⟨q.2, true⟩, true) :=
      (hlit.comp Prof.litP').pair (PTS.const true)
    have hd : PTS M fun q : Circuit × ℕ => (Prof.dflt, false) :=
      (PTS.const Prof.dflt).pair (PTS.const false)
    have hn : PTS M fun C : Circuit => List.range (C.n + C.gates.length) :=
      PTS.range' (Circuit.n'.add (PTS.length' Circuit.gates'))
    have hC : PTS M fun q : Circuit × ℕ => q.1 := PTS.fst
    exact (PTS.map₂ hn (PTS.ite (c := fun q : Circuit × ℕ => q.2 < q.1.n)
      (PTS.lt PTS.snd (hC.comp Circuit.n')) hl hd)).of_eq fun C => profsAt_zero C
  | succ d ih =>
    have hn : PTS M fun C : Circuit => List.range (C.n + C.gates.length) :=
      PTS.range' (Circuit.n'.add (PTS.length' Circuit.gates'))
    have hshape : PTS M fun q : Circuit × ℕ => (q.1, profsAt d q.1, q.2) :=
      PTS.fst.pair ((PTS.fst.comp ih).pair PTS.snd)
    exact (PTS.map₂ hn (hshape.comp pts_profNodeAt)).of_eq fun C => profsAt_succ d C

/-- **The profile of the output node is computed in polynomial time.** -/
theorem pts_outProf (d : ℕ) : PTS M (outProf d) := by
  have hi : PTS M fun C : Circuit => C.n + C.gates.length - 1 :=
    (Circuit.n'.add (PTS.length' Circuit.gates')).sub (PTS.const 1)
  exact (PTS.getD' (pts_profsAt d) hi (Prof.dflt, false)).of_eq fun C => outProf_eq d C

end GateTime

/-! ### The descriptors of the vertices -/

/-- The descriptor of the slot `s` holding the variable `u`. -/
def slotD (s u : ℕ) : NDesc := ⟨0, s, u, 0, 0, 0, 0, 0⟩

/-- The descriptor of the selection `(i, j, r, p₁, p₂)`. -/
def selD (i j r p1 p2 : ℕ) : NDesc := ⟨1, i, j, r, p1, p2, 0, 0⟩

/-- The descriptor of the certificate `(i, s, s', j, r, u, u')`. -/
def negD (i s s' j r u u' : ℕ) : NDesc := ⟨2, i, s, s', j, r, u, u'⟩

/-- The descriptor of the gap `(i, g, j, lo, hi)`. -/
def gapD (i g j lo hi : ℕ) : NDesc := ⟨3, i, g, j, lo, hi, 0, 0⟩

theorem numD_slot (k n m W R : ℕ) (cnf : List (List Leaf)) (q : SlotR k n) :
    numD (Sum.inl q : Vert k n m W R cnf) = slotD q.s q.u := rfl

theorem numD_sel (k n m W R : ℕ) (cnf : List (List Leaf)) (q : SelV k m W R cnf) :
    numD (Sum.inr (Sum.inl q) : Vert k n m W R cnf) = selD q.1.i q.1.j q.1.r q.1.p1 q.1.p2 := rfl

theorem numD_neg (k n m W R : ℕ) (cnf : List (List Leaf)) (q : NegV m k W R n cnf) :
    numD (Sum.inr (Sum.inr (Sum.inl q)) : Vert k n m W R cnf) =
      negD q.1.i q.1.s q.1.s' q.1.j q.1.r q.1.u q.1.u' := rfl

theorem numD_gap (k n m W R : ℕ) (cnf : List (List Leaf)) (q : GapV k m W n cnf) :
    numD (Sum.inr (Sum.inr (Sum.inr q)) : Vert k n m W R cnf) = gapD q.1.i q.1.g q.1.j q.1.lo q.1.hi :=
  rfl

/-- The ranges of the two indices of a slot. -/
def slotTuples (k n : ℕ) : List (ℕ × ℕ) := List.range k ×ˢ List.range n

/-- The ranges of the five indices of a selection. -/
def selTuples (m W R k : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  List.range m ×ˢ (List.range W ×ˢ (List.range R ×ˢ (List.range (k + 1) ×ˢ List.range (k + 1))))

/-- The ranges of the seven indices of a certificate. -/
def negTuples (m k W R n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  List.range m ×ˢ
    (List.range k ×ˢ
      (List.range k ×ˢ (List.range W ×ˢ (List.range R ×ˢ (List.range n ×ˢ List.range n)))))

/-- The ranges of the five indices of a gap. -/
def gapTuples (m k W n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  List.range m ×ˢ (List.range (k + 1) ×ˢ (List.range W ×ˢ (List.range (n + 1) ×ˢ List.range (n + 1))))

/-- The valid selections, as descriptors. -/
def selL (m W R k : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (selTuples m W R k).filter (fun q => selValidD cnf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) |>.map
    (fun q => selD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- The valid certificates, as descriptors. -/
def negL (m k W R n : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (negTuples m k W R n).filter
      (fun q => negValidD cnf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2) |>.map
    (fun q => negD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)

/-- The valid gaps, as descriptors. -/
def gapL (m k W n : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (gapTuples m k W n).filter (fun q => gapValidD k cnf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) |>.map
    (fun q => gapD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- **The descriptors of the vertices of the graph, from numbers**: the slots, then the valid
selections, certificates and gaps, each in the order of the ranges of its indices. -/
def ndescL (k n m W R : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (slotTuples k n).map (fun q => slotD q.1 q.2) ++ (selL m W R k cnf ++ (negL m k W R n cnf ++
    gapL m k W n cnf))

/-! ### The descriptors in the order of the enumeration -/

/-- The range of numbers is the range of `Fin` values as numbers. -/
theorem map_coe_finRange (n : ℕ) :
    List.map (fun x : Fin n => (x : ℕ)) (List.finRange n) = List.range n :=
  List.map_coe_finRange_eq_range

theorem toList_slot : ∀ (k n m W R : ℕ) (cnf : List (List Leaf)),
    (FinEnum.toList (SlotR k n)).map (fun q => numD (Sum.inl q : Vert k n m W R cnf)) =
      (slotTuples k n).map (fun q => slotD q.1 q.2) := by
  intro k n m W R cnf
  show (FinEnum.toList (SlotR k n)).map (fun q : SlotR k n => slotD q.s q.u) = _
  unfold instFinEnumSlotR slotTuples
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_fin k, FinEnum.toList_fin n,
    List.map_map]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.map_map]
  rfl

theorem toList_sel : ∀ (k n m W R : ℕ) (cnf : List (List Leaf)),
    (FinEnum.toList (SelV k m W R cnf)).map (fun q => numD (Sum.inr (Sum.inl q) : Vert k n m W R cnf)) =
      selL m W R k cnf := by
  intro k n m W R cnf
  show (FinEnum.toList (SelV k m W R cnf)).map
      (fun q : SelV k m W R cnf => selD q.1.i q.1.j q.1.r q.1.p1 q.1.p2) = _
  unfold selL selTuples
  rw [FinEnum.toList_subtype (fun q : SelR m W R k => selValidD cnf q.i q.j q.r q.p1 q.p2 = true),
    List.map_filterMap_dite _ _ (fun q : SelR m W R k => selD q.i q.j q.r q.p1 q.p2)]
  unfold instFinEnumSelR
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod,
    FinEnum.toList_prod, List.filter_map, List.map_map, FinEnum.toList_fin m, FinEnum.toList_fin W,
    FinEnum.toList_fin R, FinEnum.toList_fin (k + 1)]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    List.map_map, Bool.decide_eq_true]
  rfl

theorem toList_neg : ∀ (k n m W R : ℕ) (cnf : List (List Leaf)),
    (FinEnum.toList (NegV m k W R n cnf)).map
      (fun q => numD (Sum.inr (Sum.inr (Sum.inl q)) : Vert k n m W R cnf)) = negL m k W R n cnf := by
  intro k n m W R cnf
  show (FinEnum.toList (NegV m k W R n cnf)).map
      (fun q : NegV m k W R n cnf => negD q.1.i q.1.s q.1.s' q.1.j q.1.r q.1.u q.1.u') = _
  unfold negL negTuples
  rw [FinEnum.toList_subtype (fun q : NegR m k W R n =>
    negValidD cnf q.i q.s q.s' q.j q.r q.u q.u' = true),
    List.map_filterMap_dite _ _ (fun q : NegR m k W R n => negD q.i q.s q.s' q.j q.r q.u q.u')]
  unfold instFinEnumNegR
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod,
    FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod, List.filter_map, List.map_map,
    FinEnum.toList_fin m, FinEnum.toList_fin k, FinEnum.toList_fin W, FinEnum.toList_fin R,
    FinEnum.toList_fin n]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    List.map_map, Bool.decide_eq_true]
  rfl

theorem toList_gap : ∀ (k n m W R : ℕ) (cnf : List (List Leaf)),
    (FinEnum.toList (GapV k m W n cnf)).map
      (fun q => numD (Sum.inr (Sum.inr (Sum.inr q)) : Vert k n m W R cnf)) = gapL m k W n cnf := by
  intro k n m W R cnf
  show (FinEnum.toList (GapV k m W n cnf)).map
      (fun q : GapV k m W n cnf => gapD q.1.i q.1.g q.1.j q.1.lo q.1.hi) = _
  unfold gapL gapTuples
  rw [FinEnum.toList_subtype (fun q : GapR m k W n => gapValidD k cnf q.i q.g q.j q.lo q.hi = true),
    List.map_filterMap_dite _ _ (fun q : GapR m k W n => gapD q.i q.g q.j q.lo q.hi)]
  unfold instFinEnumGapR
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod,
    FinEnum.toList_prod, List.filter_map, List.map_map, FinEnum.toList_fin m,
    FinEnum.toList_fin (k + 1), FinEnum.toList_fin W, FinEnum.toList_fin (n + 1)]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    List.map_map, Bool.decide_eq_true]
  rfl

/-- **The descriptors in the order of the enumeration** are those of the list of descriptors. -/
theorem map_numD_toList (k n m W R : ℕ) (cnf : List (List Leaf)) :
    (FinEnum.toList (Vert k n m W R cnf)).map numD = ndescL k n m W R cnf := by
  simp only [FinEnum.toList_sum, List.map_append, List.map_map']
  unfold ndescL
  rw [toList_slot k n m W R cnf, ← toList_sel k n m W R cnf, ← toList_neg k n m W R cnf,
    ← toList_gap k n m W R cnf]

/-! ### The code of the graph through the descriptors -/

/-- No descriptor is adjacent to itself. -/
theorem adjD_refl (k : ℕ) (cnf : List (List Leaf)) (a : NDesc) : adjD k cnf a a = false := by
  simp [adjD, adjEqD, slotSlotD, slotSlotP]

/-- Adjacency of the descriptors of two vertices is the adjacency of the vertices. -/
theorem adjD_numD (k n m W R : ℕ) (cnf : List (List Leaf)) (u v : Vert k n m W R cnf) :
    adjD k cnf (numD u) (numD v) = decide ((wcG k cnf n m W R).Adj u v) := by
  have h : ∀ (u v : Vert k n m W R cnf), ((wcG k cnf n m W R).Adj u v ↔ u ≠ v ∧
      adjD k cnf (numD u) (numD v) = true) := fun u v => wcG_adj
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ (wcG k cnf n m W R).Adj u u := wcG_not_adj_of_lv rfl
    have hd : decide ((wcG k cnf n m W R).Adj u u) = false := by
      rw [Bool.decide_congr (show (wcG k cnf n m W R).Adj u u ↔ False from ⟨hnot, False.elim⟩)]
      rfl
    rw [hd, adjD_refl]
  · have htp : (wcG k cnf n m W R).Adj u v ↔ adjD k cnf (numD u) (numD v) = true := by
      rw [h u v, and_iff_right huv]
    rw [Bool.decide_congr htp, Bool.decide_eq_true]

/-- **The code of the graph through the descriptors.** -/
theorem toData_wcGraph (k n m W R : ℕ) (cnf : List (List Leaf)) :
    (wcGraph k cnf n m W R).toData = matrixOf (ndescL k n m W R cnf) (adjD k cnf) := by
  rw [wcGraph, GraphCode.toData_ofGraph_eq _ numD (adjD k cnf) ?_, map_numD_toList]
  exact adjD_numD k n m W R cnf

/-! ### Conjunction and disjunction of a mapped list -/

/-- The conjunction of the values of a polynomial-time function on a computed list. -/
theorem PTS.allOf {M : CostModel} {γ : Type} [Code γ] {α : Type} [Code α] {L : γ → List α}
    {p : γ → α → Bool} (hL : PTS M L) (hp : PTS M fun q : γ × α => p q.1 q.2) :
    PTS M fun a => (L a).all (p a) :=
  ((PTS.ident.pair hL).comp (PTS.allMap hp)).of_eq fun _ => rfl

/-- The disjunction of the values of a polynomial-time function on a computed list. -/
theorem PTS.anyOf {M : CostModel} {γ : Type} [Code γ] {α : Type} [Code α] {L : γ → List α}
    {p : γ → α → Bool} (hL : PTS M L) (hp : PTS M fun q : γ × α => p q.1 q.2) :
    PTS M fun a => (L a).any (p a) :=
  ((PTS.ident.pair hL).comp ((PTS.map hp).comp PTS.any)).of_eq fun _ => (List.any_map_id _ _).symm

/-- Filtering a list by a polynomial-time test, without an environment. -/
theorem PTS.filter' {M : CostModel} {α : Type} [Code α] {p : α → Bool} (hp : PTS M p) :
    PTS M (List.filter p) :=
  (((PTS.const ()).pair PTS.ident).comp (PTS.filter (PTS.snd.comp hp).1)).of_eq fun _ => rfl

/-- The conjunction of the values of a polynomial-time function on a list. -/
theorem PTS.all' {M : CostModel} {α : Type} [Code α] {p : α → Bool} (hp : PTS M p) :
    PTS M fun l : List α => l.all p :=
  ((PTS.map' hp).comp PTS.all).of_eq fun l => List.all_map_id l p

/-- The disjunction of the values of a polynomial-time function on a list. -/
theorem PTS.any' {M : CostModel} {α : Type} [Code α] {p : α → Bool} (hp : PTS M p) :
    PTS M fun l : List α => l.any p :=
  ((PTS.map' hp).comp PTS.any).of_eq fun l => (List.any_map_id p l).symm

/-! ### The rows of a leaf in polynomial time -/

section Rows

variable {M : CostModel}

theorem pts_inGap : PTS M fun q : ℕ × ℕ × ℕ => inGap q.1 q.2.1 q.2.2 := by
  unfold inGap
  pts

theorem pts_hInD : PTS M fun q : List Lit × ℕ × ℕ => hInD q.1 q.2.1 q.2.2 := by
  unfold hInD
  have h1 : PTS M fun q : List Lit × ℕ × ℕ => q.1.all fun l => l.pos :=
    PTS.allOf PTS.fst (PTS.snd.comp Lit.pos')
  have h2 : PTS M fun q : List Lit × ℕ × ℕ => q.1.any fun l => l.pos :=
    PTS.anyOf PTS.fst (PTS.snd.comp Lit.pos')
  have hs : PTS M fun q : (List Lit × ℕ × ℕ) × Lit => (q.1.2.1, q.1.2.2, q.2.v) :=
    (PTS.fst.comp PTS.snd.fst').pair
      ((PTS.fst.comp PTS.snd.snd').pair (PTS.snd.comp Lit.v'))
  have h3 : PTS M fun q : List Lit × ℕ × ℕ => q.1.all fun l => inGap q.2.1 q.2.2 l.v :=
    PTS.allOf PTS.fst (hs.comp pts_inGap)
  exact (h1.and' h2).and' h3

theorem pts_hBetweenD : PTS M fun q : List Lit × ℕ × ℕ × ℕ × ℕ =>
    hBetweenD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold hBetweenD
  have h1 : PTS M fun q : List Lit × ℕ × ℕ × ℕ × ℕ => q.1.all fun l => l.pos :=
    PTS.allOf PTS.fst (PTS.snd.comp Lit.pos')
  have hs1 : PTS M fun q : (List Lit × ℕ × ℕ × ℕ × ℕ) × Lit => (q.1.2.1, q.1.2.2.1, q.2.v) :=
    (PTS.fst.comp PTS.snd.fst').pair
      ((PTS.fst.comp PTS.snd.snd'.fst').pair (PTS.snd.comp Lit.v'))
  have hs2 : PTS M fun q : (List Lit × ℕ × ℕ × ℕ × ℕ) × Lit => (q.1.2.2.2.1, q.1.2.2.2.2, q.2.v) :=
    (PTS.fst.comp PTS.snd.snd'.snd'.fst').pair
      ((PTS.fst.comp PTS.snd.snd'.snd'.snd').pair (PTS.snd.comp Lit.v'))
  have h2 : PTS M fun q : List Lit × ℕ × ℕ × ℕ × ℕ => q.1.any fun l => inGap q.2.1 q.2.2.1 l.v :=
    PTS.anyOf PTS.fst (hs1.comp pts_inGap)
  have h3 : PTS M fun q : List Lit × ℕ × ℕ × ℕ × ℕ =>
      q.1.any fun l => inGap q.2.2.2.1 q.2.2.2.2 l.v :=
    PTS.anyOf PTS.fst (hs2.comp pts_inGap)
  have h4 : PTS M fun q : List Lit × ℕ × ℕ × ℕ × ℕ =>
      q.1.all fun l => inGap q.2.1 q.2.2.1 l.v || inGap q.2.2.2.1 q.2.2.2.2 l.v :=
    PTS.allOf PTS.fst ((hs1.comp pts_inGap).or' (hs2.comp pts_inGap))
  exact ((h1.and' h2).and' h3).and' h4

theorem pts_cRowD : PTS M fun q : List Lit × ℕ × ℕ × ℕ => cRowD q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold cRowD
  have hs : PTS M fun q : (List Lit × ℕ × ℕ × ℕ) × Lit => (q.1.2.1, q.1.2.2.1, q.2.v) :=
    (PTS.fst.comp PTS.snd.fst').pair ((PTS.fst.comp PTS.snd.snd'.fst').pair (PTS.snd.comp Lit.v'))
  have hv : PTS M fun q : (List Lit × ℕ × ℕ × ℕ) × Lit => decide (q.2.v = q.1.2.2.2) :=
    PTS.eq' (PTS.snd.comp Lit.v') (PTS.fst.comp PTS.snd.snd'.snd')
  have h1 : PTS M fun q : List Lit × ℕ × ℕ × ℕ =>
      q.1.all fun l => !l.pos || inGap q.2.1 q.2.2.1 l.v :=
    PTS.allOf PTS.fst ((PTS.not' (PTS.snd.comp Lit.pos')).or' (hs.comp pts_inGap))
  have h2 : PTS M fun q : List Lit × ℕ × ℕ × ℕ => q.1.all fun l => l.pos || decide (l.v = q.2.2.2) :=
    PTS.allOf PTS.fst ((PTS.snd.comp Lit.pos').or' hv)
  have h3 : PTS M fun q : List Lit × ℕ × ℕ × ℕ => q.1.any fun l => l.pos :=
    PTS.anyOf PTS.fst (PTS.snd.comp Lit.pos')
  have h4 : PTS M fun q : List Lit × ℕ × ℕ × ℕ => q.1.any fun l => !l.pos && decide (l.v = q.2.2.2) :=
    PTS.anyOf PTS.fst ((PTS.not' (PTS.snd.comp Lit.pos')).and' hv)
  exact ((h1.and' h2).and' h3).and' h4

/-! ### The rows of a leaf -/

theorem pts_isPi : PTS M (Leaf.isPi) := Leaf.isBig'.and' (Leaf.g'.comp Big.pos')

theorem pts_isSigma : PTS M (Leaf.isSigma) := Leaf.isBig'.and' (PTS.not' (Leaf.g'.comp Big.pos'))

theorem pts_piRows : PTS M (Leaf.piRows) :=
  (PTS.cond' pts_isPi (Leaf.g'.comp Big.lits') (PTS.const [])).of_eq fun _ => rfl

/-- The large gate of a leaf with an index: the row at the index. -/
theorem pts_rowOf : PTS M fun q : Leaf × ℕ => Leaf.rowOf q.1 q.2 :=
  PTS.getD' (PTS.fst.comp (Leaf.g'.comp Big.lits')) PTS.snd []

theorem pts_beqBool {α : Type} [Code α] {f g : α → Bool} (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => decide (f a = g a) :=
  (PTS.cond' hf hg (PTS.not' hg)).of_eq fun a => by cases f a <;> simp

theorem pts_selRowOK : PTS M fun q : Leaf × ℕ => Leaf.selRowOK q.1 q.2 := by
  unfold Leaf.selRowOK
  have h0 : PTS M fun q : Leaf × ℕ => decide (q.2 < q.1.g.lits.length) :=
    PTS.lt' PTS.snd (PTS.length' (PTS.fst.comp (Leaf.g'.comp Big.lits')))
  have hany : PTS M fun q : Leaf × ℕ => q.1.g.lits.any fun ρ => decide (ρ.length = 0) :=
    PTS.anyOf (PTS.fst.comp (Leaf.g'.comp Big.lits')) (PTS.eq' (PTS.length' PTS.snd) (PTS.const 0))
  have h1 : PTS M fun q : Leaf × ℕ =>
      decide (q.2 = 0) && !q.1.g.lits.any fun ρ => decide (ρ.length = 0) :=
    (PTS.eq' PTS.snd (PTS.const 0)).and' (PTS.not' hany)
  have h2 : PTS M fun q : Leaf × ℕ => decide (q.2 = 0) := PTS.eq' PTS.snd (PTS.const 0)
  exact PTS.cond' (PTS.fst.comp Leaf.isBig') (PTS.cond' (PTS.fst.comp pts_isSigma) h0 h1) h2

/-- The positive literals of a row, as variables. -/
theorem pts_posLits : PTS M fun ρ : List Lit => ρ.filter (fun l => l.pos) |>.map Lit.v :=
  (PTS.filter' Lit.pos').comp (PTS.map' Lit.v') |>.of_eq fun _ => rfl

/-- The negative literals of a row, as singletons. -/
theorem pts_negLits : PTS M fun ρ : List Lit => ρ.filter (fun l => !l.pos) |>.map fun l => [l.v] :=
  (PTS.filter' (PTS.not' Lit.pos')).comp (PTS.map' (PTS.cons' Lit.v' (PTS.const []))) |>.of_eq
    fun _ => rfl

/-- The rows of negative literals only, as lists of variables. -/
theorem pts_negRows : PTS M fun ρs : List (List Lit) =>
    ρs.filter (fun ρ => ρ.all fun l => !l.pos) |>.map (List.map Lit.v) :=
  (PTS.filter' (PTS.all' (PTS.not' Lit.pos'))).comp (PTS.map' (PTS.map' Lit.v')) |>.of_eq fun _ => rfl

theorem pts_reqs : PTS M fun q : Leaf × ℕ => Leaf.reqs q.1 q.2 := by
  unfold Leaf.reqs
  have h1 : PTS M fun q : Leaf × ℕ => q.1.rowOf q.2 |>.filter (fun l => l.pos) |>.map Lit.v :=
    (pts_rowOf.comp pts_posLits).of_eq fun _ => rfl
  have h2 : PTS M fun q : Leaf × ℕ => [q.1.l.v] :=
    PTS.cons' (PTS.fst.comp (Leaf.l'.comp Lit.v')) (PTS.const [])
  exact PTS.cond' (PTS.fst.comp Leaf.isBig') (PTS.cond' (PTS.fst.comp pts_isSigma) h1 (PTS.const []))
    (PTS.cond' (PTS.fst.comp (Leaf.l'.comp Lit.pos')) h2 (PTS.const []))

theorem pts_negSets : PTS M fun q : Leaf × ℕ => Leaf.negSets q.1 q.2 := by
  unfold Leaf.negSets
  have hsig : PTS M fun q : Leaf × ℕ =>
      q.1.rowOf q.2 |>.filter (fun l => !l.pos) |>.map fun l => [l.v] :=
    (pts_rowOf.comp pts_negLits).of_eq fun _ => rfl
  have hpi : PTS M fun q : Leaf × ℕ =>
      q.1.piRows.filter (fun ρ => ρ.all fun l => !l.pos) |>.map (List.map Lit.v) :=
    ((PTS.fst.comp pts_piRows).comp pts_negRows).of_eq fun _ => rfl
  have hlit : PTS M fun q : Leaf × ℕ => [[q.1.l.v]] :=
    PTS.cons' (PTS.cons' (PTS.fst.comp (Leaf.l'.comp Lit.v')) (PTS.const [])) (PTS.const [])
  exact PTS.cond' (PTS.fst.comp Leaf.isBig')
    (PTS.cond' (PTS.fst.comp pts_isSigma) hsig hpi)
    (PTS.cond' (PTS.fst.comp (Leaf.l'.comp Lit.pos')) (PTS.const []) hlit)

end Rows

/-! ### The validity of a vertex, from its clause and its leaf -/

section Valid

variable {M : CostModel}

/-- A selection is valid, from its clause and its leaf. -/
def selValidL (cl : List Leaf) (j : ℕ) (z : Leaf) (r p1 p2 : ℕ) : Bool :=
  decide (j < cl.length) && z.selRowOK r &&
    (!decide (0 < (z.reqs r).length) || !decide (p1 = 0)) &&
    (!decide (1 < (z.reqs r).length) || !decide (p2 = 0))

/-- A certificate is valid, from its clause and its leaf. -/
def negValidL (cl : List Leaf) (j : ℕ) (z : Leaf) (r u u' : ℕ) : Bool :=
  decide (j < cl.length) && z.selRowOK r &&
    (z.negSets r).all fun N => !(N.all fun a => decide (a = u) || decide (a = u'))

/-- A gap is valid, from its clause and its leaf. -/
def gapValidL (k : ℕ) (cl : List Leaf) (j : ℕ) (z : Leaf) (g lo hi : ℕ) : Bool :=
  (decide (j < cl.length) && decide (gapEndsP k g lo hi)) && !z.piRows.any fun ρ => hInD ρ lo hi

theorem selValidD_eq (cnf : List (List Leaf)) (i j r p1 p2 : ℕ) :
    selValidD cnf i j r p1 p2 = selValidL (clauseOf cnf i) j (leafOf cnf i j) r p1 p2 := by
  unfold selValidD selValidP selValidL
  simp only [decide_and', decide_imp', decide_ne', Bool.decide_eq_true, Bool.and_assoc]

theorem negValidD_eq (cnf : List (List Leaf)) (i s s' j r u u' : ℕ) :
    negValidD cnf i s s' j r u u' = negValidL (clauseOf cnf i) j (leafOf cnf i j) r u u' := rfl

theorem gapValidD_eq (k : ℕ) (cnf : List (List Leaf)) (i g j lo hi : ℕ) :
    gapValidD k cnf i g j lo hi = gapValidL k (clauseOf cnf i) j (leafOf cnf i j) g lo hi := rfl

theorem pts_selValidL : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
    selValidL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  unfold selValidL
  have hj : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => decide (q.2.1 < q.1.length) :=
    PTS.lt' PTS.snd.fst' (PTS.length' PTS.fst)
  have hz : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.1 := PTS.snd.snd'.fst'
  have hr : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have hp1 : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.fst'
  have hp2 : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.2.2 :=
    PTS.snd.snd'.snd'.snd'.snd'
  have hsel : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.1.selRowOK q.2.2.2.1 :=
    (hz.pair hr).comp pts_selRowOK
  have hlen : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      (q.2.2.1.reqs q.2.2.2.1).length := PTS.length' ((hz.pair hr).comp pts_reqs)
  have h1 : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      (!decide (0 < (q.2.2.1.reqs q.2.2.2.1).length) || !decide (q.2.2.2.2.1 = 0)) :=
    (PTS.not' (PTS.lt' (PTS.const 0) hlen)).or' (PTS.not' (PTS.eq' hp1 (PTS.const 0)))
  have h2 : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      (!decide (1 < (q.2.2.1.reqs q.2.2.2.1).length) || !decide (q.2.2.2.2.2 = 0)) :=
    (PTS.not' (PTS.lt' (PTS.const 1) hlen)).or' (PTS.not' (PTS.eq' hp2 (PTS.const 0)))
  exact ((hj.and' hsel).and' h1).and' h2

theorem pts_negValidL : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
    negValidL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  unfold negValidL
  have hj : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => decide (q.2.1 < q.1.length) :=
    PTS.lt' PTS.snd.fst' (PTS.length' PTS.fst)
  have hz : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.1 := PTS.snd.snd'.fst'
  have hr : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have hsel : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.1.selRowOK q.2.2.2.1 :=
    (hz.pair hr).comp pts_selRowOK
  have hsets : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.1.negSets q.2.2.2.1 :=
    (hz.pair hr).comp pts_negSets
  have hin : PTS M fun q : (List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ) × List ℕ =>
      !(q.2.all fun a => decide (a = q.1.2.2.2.2.1) || decide (a = q.1.2.2.2.2.2)) :=
    PTS.not' (PTS.allOf PTS.snd ((PTS.eq' PTS.snd
      ((PTS.fst.comp PTS.fst).comp PTS.snd.snd'.snd'.snd'.fst')).or'
      (PTS.eq' PTS.snd ((PTS.fst.comp PTS.fst).comp PTS.snd.snd'.snd'.snd'.snd'))))
  have hall : PTS M fun q : List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      q.2.2.1.negSets q.2.2.2.1 |>.all fun N =>
        !(N.all fun a => decide (a = q.2.2.2.2.1) || decide (a = q.2.2.2.2.2)) :=
    PTS.allOf hsets hin
  exact (hj.and' hsel).and' hall

theorem pts_gapEnds :
    PTS M fun q : ℕ × ℕ × ℕ × ℕ => decide (gapEndsP q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  simp only [gapEndsP, decide_and', decide_iff']
  exact (pts_beqBool (PTS.eq' PTS.snd.fst' (PTS.const 0))
      (PTS.eq' PTS.snd.snd'.fst' (PTS.const 0))).and'
    (pts_beqBool (PTS.eq' PTS.snd.fst' PTS.fst) (PTS.eq' PTS.snd.snd'.snd' (PTS.const 0)))

theorem pts_gapValidL : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
    gapValidL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  unfold gapValidL
  have hj : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      decide (q.2.2.1 < q.2.1.length) :=
    PTS.lt' PTS.snd.snd'.fst' (PTS.length' PTS.snd.fst')
  have hg : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.fst'
  have hlo : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.snd'.fst'
  have hhi : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ => q.2.2.2.2.2.2 :=
    PTS.snd.snd'.snd'.snd'.snd'.snd'
  have hends : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      decide (gapEndsP q.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2) :=
    (PTS.fst.pair (hg.pair (hlo.pair hhi))).comp pts_gapEnds
  have hs : PTS M fun q : (ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ) × List Lit =>
      (q.2, q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2) :=
    PTS.snd.pair ((PTS.fst.comp hlo).pair (PTS.fst.comp hhi))
  have hany : PTS M fun q : ℕ × List Leaf × ℕ × Leaf × ℕ × ℕ × ℕ =>
      q.2.2.2.1.piRows.any fun ρ => hInD ρ q.2.2.2.2.2.1 q.2.2.2.2.2.2 :=
    PTS.anyOf ((PTS.snd.snd'.snd'.fst').comp pts_piRows) (hs.comp pts_hInD)
  exact (hj.and' hends).and' (PTS.not' hany)

end Valid

/-! ### The entries of the clauses in polynomial time -/

section Adj

variable {M : CostModel}

/-- The clause `i` of a list of clauses. -/
theorem pts_clauseOf : PTS M fun q : List (List Leaf) × ℕ => clauseOf q.1 q.2 :=
  PTS.getD' PTS.fst PTS.snd []

/-- The leaf `j` of the clause `i` of a list of clauses. -/
theorem pts_leafOf : PTS M fun q : List (List Leaf) × ℕ × ℕ => leafOf q.1 q.2.1 q.2.2 :=
  PTS.getD' ((PTS.fst.pair PTS.snd.fst').comp pts_clauseOf) PTS.snd.snd' Leaf.dflt

/-- The required variable `t` of the selection `(i, j, r)`. -/
theorem pts_reqAt : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ =>
    reqAt q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hleaf : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ => leafOf q.1 q.2.1 q.2.2.1 :=
    (PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.fst')).comp pts_leafOf
  have hreqs : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ =>
      (leafOf q.1 q.2.1 q.2.2.1).reqs q.2.2.2.1 :=
    (hleaf.pair PTS.snd.snd'.snd'.fst').comp pts_reqs
  exact (hreqs.pair PTS.snd.snd'.snd'.snd').comp (PTS.getD' PTS.fst PTS.snd 0) |>.of_eq fun _ => rfl

/-- Some row of the leaf `(i, j)` is of the third kind for the gap `(lo, hi)` and `v`. -/
theorem pts_cRowAny : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ =>
    cRowAny q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hleaf : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ => leafOf q.1 q.2.1 q.2.2.1 :=
    (PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.fst')).comp pts_leafOf
  have hs : PTS M fun q : (List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ) × List Lit =>
      (q.2, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2) :=
    PTS.snd.pair ((PTS.fst.comp PTS.snd.snd'.snd'.fst').pair
      ((PTS.fst.comp PTS.snd.snd'.snd'.snd'.fst').pair (PTS.fst.comp PTS.snd.snd'.snd'.snd'.snd')))
  exact PTS.anyOf (hleaf.comp pts_piRows) (hs.comp pts_cRowD) |>.of_eq fun _ => rfl

/-- Some row of the leaf `(i, j)` is of the second kind for the gaps `(lo, hi)` and `(lo', hi')`. -/
theorem pts_hBetweenAny : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    hBetweenAny q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  have hleaf :
    PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => leafOf q.1 q.2.1 q.2.2.1 :=
    (PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.fst')).comp pts_leafOf
  have hs : PTS M fun q : (List (List Leaf) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List Lit =>
      (q.2, q.1.2.2.2.1, q.1.2.2.2.2.1, q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2) :=
    PTS.snd.pair ((PTS.fst.comp PTS.snd.snd'.snd'.fst').pair
      ((PTS.fst.comp PTS.snd.snd'.snd'.snd'.fst').pair
        ((PTS.fst.comp PTS.snd.snd'.snd'.snd'.snd'.fst').pair
          (PTS.fst.comp PTS.snd.snd'.snd'.snd'.snd'.snd'))))
  exact PTS.anyOf (hleaf.comp pts_piRows) (hs.comp pts_hBetweenD) |>.of_eq fun _ => rfl

/-- The data of the adjacency of two descriptors: the budget, the clauses, and the two
descriptors. -/
abbrev AdjEnv := ℕ × List (List Leaf) × NDesc × NDesc

theorem AdjEnv.k' : PTS M fun q : AdjEnv => q.1 := PTS.fst
theorem AdjEnv.cnf' : PTS M fun q : AdjEnv => q.2.1 := PTS.snd.fst'
theorem AdjEnv.a' : PTS M fun q : AdjEnv => q.2.2.1 := PTS.snd.snd'.fst'
theorem AdjEnv.b' : PTS M fun q : AdjEnv => q.2.2.2 := PTS.snd.snd'.snd'

/-- The fields of the two descriptors. -/
theorem AdjEnv.ac1 : PTS M fun q : AdjEnv => q.2.2.1.c1 := AdjEnv.a'.comp NDesc.c1'
theorem AdjEnv.ac2 : PTS M fun q : AdjEnv => q.2.2.1.c2 := AdjEnv.a'.comp NDesc.c2'
theorem AdjEnv.ac3 : PTS M fun q : AdjEnv => q.2.2.1.c3 := AdjEnv.a'.comp NDesc.c3'
theorem AdjEnv.ac4 : PTS M fun q : AdjEnv => q.2.2.1.c4 := AdjEnv.a'.comp NDesc.c4'
theorem AdjEnv.ac5 : PTS M fun q : AdjEnv => q.2.2.1.c5 := AdjEnv.a'.comp NDesc.c5'
theorem AdjEnv.bc1 : PTS M fun q : AdjEnv => q.2.2.2.c1 := AdjEnv.b'.comp NDesc.c1'
theorem AdjEnv.bc2 : PTS M fun q : AdjEnv => q.2.2.2.c2 := AdjEnv.b'.comp NDesc.c2'
theorem AdjEnv.bc3 : PTS M fun q : AdjEnv => q.2.2.2.c3 := AdjEnv.b'.comp NDesc.c3'
theorem AdjEnv.bc4 : PTS M fun q : AdjEnv => q.2.2.2.c4 := AdjEnv.b'.comp NDesc.c4'
theorem AdjEnv.bc5 : PTS M fun q : AdjEnv => q.2.2.2.c5 := AdjEnv.b'.comp NDesc.c5'
theorem AdjEnv.ac6 : PTS M fun q : AdjEnv => q.2.2.1.c6 := AdjEnv.a'.comp NDesc.c6'
theorem AdjEnv.ac7 : PTS M fun q : AdjEnv => q.2.2.1.c7 := AdjEnv.a'.comp NDesc.c7'
theorem AdjEnv.bc6 : PTS M fun q : AdjEnv => q.2.2.2.c6 := AdjEnv.b'.comp NDesc.c6'
theorem AdjEnv.bc7 : PTS M fun q : AdjEnv => q.2.2.2.c7 := AdjEnv.b'.comp NDesc.c7'
theorem AdjEnv.atag : PTS M fun q : AdjEnv => q.2.2.1.tag := AdjEnv.a'.comp NDesc.tag'
theorem AdjEnv.btag : PTS M fun q : AdjEnv => q.2.2.2.tag := AdjEnv.b'.comp NDesc.tag'

/-- The required variable `t` of the selection `(b.c1, b.c2, b.c3)`, for two descriptors `a`,
`b` and a list of clauses. -/
theorem pts_reqAtB (t : ℕ) : PTS M fun q : AdjEnv => reqAt q.2.1 q.2.2.2.c1 q.2.2.2.c2 q.2.2.2.c3 t := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.2.c1, (q.2.2.2.c2, (q.2.2.2.c3, t)))) :=
    AdjEnv.cnf'.pair (AdjEnv.bc1.pair (AdjEnv.bc2.pair (AdjEnv.bc3.pair (PTS.const t))))
  exact (hs.comp pts_reqAt).of_eq fun _ => rfl

/-- `cRowAny` for the slot `a` and the gap `b`. -/
theorem pts_cRowAnyAB : PTS M fun q : AdjEnv =>
    cRowAny q.2.1 q.2.2.2.c1 q.2.2.2.c3 q.2.2.2.c4 q.2.2.2.c5 q.2.2.1.c2 := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.2.c1, (q.2.2.2.c3, (q.2.2.2.c4, (q.2.2.2.c5, q.2.2.1.c2))))) :=
    AdjEnv.cnf'.pair (AdjEnv.bc1.pair (AdjEnv.bc3.pair (AdjEnv.bc4.pair (AdjEnv.bc5.pair AdjEnv.ac2))))
  exact (hs.comp pts_cRowAny).of_eq fun _ => rfl

/-- `hBetweenAny` for the gaps `a` and `b`. -/
theorem pts_hBetweenAnyAB : PTS M fun q : AdjEnv =>
    hBetweenAny q.2.1 q.2.2.1.c1 q.2.2.1.c3 q.2.2.1.c4 q.2.2.1.c5 q.2.2.2.c4 q.2.2.2.c5 := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.1.c1, (q.2.2.1.c3, (q.2.2.1.c4, (q.2.2.1.c5, (q.2.2.2.c4, q.2.2.2.c5)))))) :=
    AdjEnv.cnf'.pair
      (AdjEnv.ac1.pair (AdjEnv.ac3.pair (AdjEnv.ac4.pair (AdjEnv.ac5.pair (AdjEnv.bc4.pair AdjEnv.bc5)))))
  exact (hs.comp pts_hBetweenAny).of_eq fun _ => rfl

/-- `hBetweenAny` for the gaps `b` and `a`. -/
theorem pts_hBetweenAnyBA : PTS M fun q : AdjEnv =>
    hBetweenAny q.2.1 q.2.2.2.c1 q.2.2.2.c3 q.2.2.1.c4 q.2.2.1.c5 q.2.2.2.c4 q.2.2.2.c5 := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.2.c1, (q.2.2.2.c3, (q.2.2.1.c4, (q.2.2.1.c5, (q.2.2.2.c4, q.2.2.2.c5)))))) :=
    AdjEnv.cnf'.pair
      (AdjEnv.bc1.pair (AdjEnv.bc3.pair (AdjEnv.ac4.pair (AdjEnv.ac5.pair (AdjEnv.bc4.pair AdjEnv.bc5)))))
  exact (hs.comp pts_hBetweenAny).of_eq fun _ => rfl

/-- The required variable `t` of the selection `(a.c1, a.c2, a.c3)`. -/
theorem pts_reqAtA (t : ℕ) : PTS M fun q : AdjEnv => reqAt q.2.1 q.2.2.1.c1 q.2.2.1.c2 q.2.2.1.c3 t := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.1.c1, (q.2.2.1.c2, (q.2.2.1.c3, t)))) :=
    AdjEnv.cnf'.pair (AdjEnv.ac1.pair (AdjEnv.ac2.pair (AdjEnv.ac3.pair (PTS.const t))))
  exact (hs.comp pts_reqAt).of_eq fun _ => rfl

/-- `cRowAny` for the slot `b` and the gap `a`. -/
theorem pts_cRowAnyBA : PTS M fun q : AdjEnv =>
    cRowAny q.2.1 q.2.2.1.c1 q.2.2.1.c3 q.2.2.1.c4 q.2.2.1.c5 q.2.2.2.c2 := by
  have hs : PTS M fun q : AdjEnv =>
      (q.2.1, (q.2.2.1.c1, (q.2.2.1.c3, (q.2.2.1.c4, (q.2.2.1.c5, q.2.2.2.c2))))) :=
    AdjEnv.cnf'.pair (AdjEnv.ac1.pair (AdjEnv.ac3.pair (AdjEnv.ac4.pair (AdjEnv.ac5.pair AdjEnv.bc2))))
  exact (hs.comp pts_cRowAny).of_eq fun _ => rfl

macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.atag)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.btag)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac1)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac2)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac3)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac4)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac5)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc1)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc2)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc3)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc4)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc5)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac6)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.ac7)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc6)
macro_rules | `(tactic| pts_ext) => `(tactic| apply AdjEnv.bc7)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_reqAtB 0)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_reqAtB 1)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_cRowAnyAB)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_hBetweenAnyAB)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_hBetweenAnyBA)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_reqAtA 0)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_reqAtA 1)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_cRowAnyBA)

/-- **Adjacency of two descriptors is decided in polynomial time.** -/
theorem pts_adjD : PTS M fun q : AdjEnv => adjD q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold adjD adj0D adjEqD slotSlotD slotSlotP slotSelD slotSelP slotNegD slotNegP slotGapD slotGapP
    selNegD selNegP selGapD selGapP gapGapD gapGapP
  simp only [decide_and', decide_or', decide_imp', decide_ne', Bool.decide_eq_false]
  pts

theorem pt_adjD : PT M fun q : AdjEnv => adjD q.1 q.2.1 q.2.2.1 q.2.2.2 := pts_adjD.1

end Adj

/-! ### The list of descriptors in polynomial time -/

section Ndesc

variable {M : CostModel}

/-- The data of the descriptor list: `k`, `n`, `m`, `W`, `R` and the clauses. -/
abbrev DescEnv := ℕ × ℕ × ℕ × ℕ × ℕ × List (List Leaf)

theorem DescEnv.k' : PTS M fun q : DescEnv => q.1 := PTS.fst
theorem DescEnv.n' : PTS M fun q : DescEnv => q.2.1 := PTS.snd.fst'
theorem DescEnv.m' : PTS M fun q : DescEnv => q.2.2.1 := PTS.snd.snd'.fst'
theorem DescEnv.W' : PTS M fun q : DescEnv => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
theorem DescEnv.R' : PTS M fun q : DescEnv => q.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.fst'
theorem DescEnv.cnf' : PTS M fun q : DescEnv => q.2.2.2.2.2 := PTS.snd.snd'.snd'.snd'.snd'

/-- A descriptor from its eight numbers. -/
theorem NDesc.mk' {α : Type} [Code α] {t c1 c2 c3 c4 c5 c6 c7 : α → ℕ} (h1 : PTS M t) (h2 : PTS M c1)
    (h3 : PTS M c2) (h4 : PTS M c3) (h5 : PTS M c4) (h6 : PTS M c5) (h7 : PTS M c6) (h8 : PTS M c7) :
    PTS M fun a => (⟨t a, c1 a, c2 a, c3 a, c4 a, c5 a, c6 a, c7 a⟩ : NDesc) :=
  (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair h8))))))).recode fun _ => rfl

macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.mk')

theorem pts_slotD : PTS M fun q : ℕ × ℕ => slotD q.1 q.2 := by unfold slotD; pts

theorem pts_selD :
    PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => selD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold selD; pts

theorem pts_negD : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    negD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  unfold negD; pts

theorem pts_gapD :
    PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => gapD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold gapD; pts

macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_slotD)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_selD)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_negD)
macro_rules | `(tactic| pts_ext) => `(tactic| apply pts_gapD)

theorem pts_slotTuples : PTS M fun q : ℕ × ℕ => slotTuples q.1 q.2 :=
  (PTS.range' PTS.fst).product' (PTS.range' PTS.snd) |>.of_eq fun _ => rfl

theorem pts_selTuples : PTS M fun q : ℕ × ℕ × ℕ × ℕ => selTuples q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ((PTS.range' PTS.fst).product' ((PTS.range' PTS.snd.fst').product'
    ((PTS.range' PTS.snd.snd'.fst').product'
      ((PTS.range' (PTS.snd.snd'.snd'.add (PTS.const 1))).product'
        (PTS.range' (PTS.snd.snd'.snd'.add (PTS.const 1))))))) |>.of_eq fun _ => rfl

theorem pts_negTuples :
    PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => negTuples q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
  ((PTS.range' PTS.fst).product' ((PTS.range' PTS.snd.fst').product'
    ((PTS.range' PTS.snd.fst').product' ((PTS.range' PTS.snd.snd'.fst').product'
      ((PTS.range' PTS.snd.snd'.snd'.fst').product'
        ((PTS.range' PTS.snd.snd'.snd'.snd').product'
          (PTS.range' PTS.snd.snd'.snd'.snd'))))))) |>.of_eq fun _ => rfl

theorem pts_gapTuples : PTS M fun q : ℕ × ℕ × ℕ × ℕ => gapTuples q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  ((PTS.range' PTS.fst).product' ((PTS.range' (PTS.snd.fst'.add (PTS.const 1))).product'
    ((PTS.range' PTS.snd.snd'.fst').product'
      ((PTS.range' (PTS.snd.snd'.snd'.add (PTS.const 1))).product'
        (PTS.range' (PTS.snd.snd'.snd'.add (PTS.const 1))))))) |>.of_eq fun _ => rfl

/-- The clause of a vertex, from the clauses and its first index. -/
theorem DescEnv.clauseJ : PTS M fun q : DescEnv × ℕ => clauseOf q.1.2.2.2.2.2 q.2 :=
  PTS.getD' (PTS.fst.comp DescEnv.cnf') PTS.snd []

/-- The leaf of a vertex, from the clauses and its first two indices. -/
theorem DescEnv.leafJR : PTS M fun q : DescEnv × ℕ × ℕ => leafOf q.1.2.2.2.2.2 q.2.1 q.2.2 :=
  PTS.getD' ((PTS.fst.pair PTS.snd.fst').comp DescEnv.clauseJ) PTS.snd.snd' Leaf.dflt

/-- The projections of the five components of a tuple `(i, j, r, p₁, p₂)`. -/
theorem T5.i {α : Type} [Code α] : PTS M fun q : α × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.1 :=
  PTS.snd.fst'
theorem T5.j {α : Type} [Code α] : PTS M fun q : α × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
  PTS.snd.snd'.fst'
theorem T5.r {α : Type} [Code α] : PTS M fun q : α × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.1 :=
  PTS.snd.snd'.snd'.fst'
theorem T5.p1 {α : Type} [Code α] : PTS M fun q : α × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.1 :=
  PTS.snd.snd'.snd'.snd'.fst'
theorem T5.p2 {α : Type} [Code α] : PTS M fun q : α × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.2 :=
  PTS.snd.snd'.snd'.snd'.snd'

/-- The check of a selection, from the clauses and its indices `(i, j, r, p₁, p₂)`. -/
theorem pts_selValidD' : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ =>
    selValidD q.1.2.2.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hcl :
    PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ => clauseOf q.1.2.2.2.2.2 q.2.1 :=
    (PTS.fst.pair T5.i).comp DescEnv.clauseJ
  have hleaf :
    PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ => leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.1 :=
    (PTS.fst.pair (T5.i.pair T5.j)).comp DescEnv.leafJR
  have hs : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (clauseOf q.1.2.2.2.2.2 q.2.1, (q.2.2.1, (leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.1,
        (q.2.2.2.1, (q.2.2.2.2.1, q.2.2.2.2.2))))) :=
    hcl.pair (T5.j.pair (hleaf.pair (T5.r.pair (T5.p1.pair T5.p2))))
  exact (hs.comp pts_selValidL).of_eq fun q => selValidD_eq _ _ _ _ _ _

/-- The check of a certificate, from the clauses and its indices `(i, s, s', j, r, u, u')`. -/
theorem pts_negValidD' : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    negValidD q.1.2.2.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
      q.2.2.2.2.2.2.2 := by
  have hj : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.fst'
  have hr : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.snd'.fst'
  have hu : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.2.2.1 :=
    PTS.snd.snd'.snd'.snd'.snd'.snd'.fst'
  have hu' : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2.2.2.2 :=
    PTS.snd.snd'.snd'.snd'.snd'.snd'.snd'
  have hcl :
    PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => clauseOf q.1.2.2.2.2.2 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp DescEnv.clauseJ
  have hleaf : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.2.2.1 :=
    (PTS.fst.pair (PTS.snd.fst'.pair hj)).comp DescEnv.leafJR
  have hs : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (clauseOf q.1.2.2.2.2.2 q.2.1, (q.2.2.2.2.1,
        (leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.2.2.1,
          (q.2.2.2.2.2.1, (q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2))))) :=
    hcl.pair (hj.pair (hleaf.pair (hr.pair (hu.pair hu'))))
  exact (hs.comp pts_negValidL).of_eq fun q => negValidD_eq _ _ _ _ _ _ _ _

/-- The check of a gap, from the clauses and its indices `(i, g, j, lo, hi)`. -/
theorem pts_gapValidD' : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ =>
    gapValidD q.1.1 q.1.2.2.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hcl :
    PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ => clauseOf q.1.2.2.2.2.2 q.2.1 :=
    (PTS.fst.pair T5.i).comp DescEnv.clauseJ
  have hleaf :
    PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ => leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.2.1 :=
    (PTS.fst.pair (T5.i.pair T5.r)).comp DescEnv.leafJR
  have hk : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ => q.1.1 := PTS.fst.comp DescEnv.k'
  have hs : PTS M fun q : DescEnv × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (q.1.1, (clauseOf q.1.2.2.2.2.2 q.2.1, (q.2.2.2.1,
        (leafOf q.1.2.2.2.2.2 q.2.1 q.2.2.2.1, (q.2.2.1, (q.2.2.2.2.1, q.2.2.2.2.2)))))) :=
    hk.pair (hcl.pair (T5.r.pair (hleaf.pair (T5.j.pair (T5.p1.pair T5.p2)))))
  exact (hs.comp pts_gapValidL).of_eq fun q => gapValidD_eq _ _ _ _ _ _ _

theorem pts_selL : PTS M fun q : DescEnv => selL q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.1 q.2.2.2.2.2 := by
  have hT : PTS M fun q : DescEnv => selTuples q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.1 :=
    (DescEnv.m'.pair (DescEnv.W'.pair (DescEnv.R'.pair DescEnv.k'))).comp pts_selTuples
  exact ((PTS.filter₂ hT pts_selValidD').comp (PTS.map' pts_selD)) |>.of_eq fun q => rfl

theorem pts_negL : PTS M fun q : DescEnv => negL q.2.2.1 q.1 q.2.2.2.1 q.2.2.2.2.1 q.2.1 q.2.2.2.2.2 := by
  have hT : PTS M fun q : DescEnv => negTuples q.2.2.1 q.1 q.2.2.2.1 q.2.2.2.2.1 q.2.1 :=
    (DescEnv.m'.pair (DescEnv.k'.pair (DescEnv.W'.pair (DescEnv.R'.pair DescEnv.n')))).comp
      pts_negTuples
  exact ((PTS.filter₂ hT pts_negValidD').comp (PTS.map' pts_negD)) |>.of_eq fun q => rfl

theorem pts_gapL : PTS M fun q : DescEnv => gapL q.2.2.1 q.1 q.2.2.2.1 q.2.1 q.2.2.2.2.2 := by
  have hT : PTS M fun q : DescEnv => gapTuples q.2.2.1 q.1 q.2.2.2.1 q.2.1 :=
    (DescEnv.m'.pair (DescEnv.k'.pair (DescEnv.W'.pair DescEnv.n'))).comp pts_gapTuples
  exact ((PTS.filter₂ hT pts_gapValidD').comp (PTS.map' pts_gapD)) |>.of_eq fun q => rfl

/-- **The list of descriptors is built in polynomial time.** -/
theorem pts_ndescL : PTS M fun q : DescEnv =>
    ndescL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  have hslots : PTS M fun q : DescEnv => (slotTuples q.1 q.2.1).map (fun q => slotD q.1 q.2) :=
    ((DescEnv.k'.pair DescEnv.n').comp pts_slotTuples).comp (PTS.map' pts_slotD) |>.of_eq fun q => rfl
  exact (hslots.append' (pts_selL.append' (pts_negL.append' pts_gapL))).of_eq fun q => rfl

end Ndesc

/-! ### The graph and the map in polynomial time -/

section Map

variable {M : CostModel}

/-- **The code of the graph of a narrow normal form from its data**, in polynomial time. -/
theorem pts_graph : PTS M fun q : DescEnv =>
    GraphCode.ofRows (matrixOf (ndescL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (adjD q.1 q.2.2.2.2.2)) := by
  have hL : PTS M fun q : DescEnv => ndescL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 :=
    pts_ndescL
  have hs : PTS M fun q : DescEnv × NDesc × NDesc => (q.1.1, (q.1.2.2.2.2.2, (q.2.1, q.2.2))) :=
    (PTS.fst.comp DescEnv.k').pair ((PTS.fst.comp DescEnv.cnf').pair (PTS.snd.fst'.pair PTS.snd.snd'))
  have hrel : PT M fun q : DescEnv × NDesc × NDesc => adjD q.1.1 q.1.2.2.2.2.2 q.2.1 q.2.2 :=
    (hs.comp pts_adjD).1
  exact ((PTS.matrixOf hL hrel).comp PTS.ofRows).of_eq fun q => rfl

/-- **The code of the graph is the code of the matrix of its descriptors.** -/
theorem enc_wcGraph (k n m W R : ℕ) (cnf : List (List Leaf)) :
    enc (wcGraph k cnf n m W R) =
      enc (GraphCode.ofRows (matrixOf (ndescL k n m W R cnf) (adjD k cnf))) := by
  have h1 := toData_wcGraph k n m W R cnf
  have h2 := GraphCode.ofRows_matrixOf (ndescL k n m W R cnf) (adjD k cnf)
  show enc (wcGraph k cnf n m W R).toData =
    enc (GraphCode.ofRows (matrixOf (ndescL k n m W R cnf) (adjD k cnf))).toData
  rw [h1, h2]

theorem pts_maxIn : PTS M maxIn :=
  ⟨pt_maxIn, PolyIn.of_poly (PolyBounded.id.add (PolyBounded.const 1)) fun C => by
    have := maxIn_le_csize C
    rw [csize_nat]
    omega⟩

/-- The bound on the rows of the large gates. -/
theorem pts_nfR : PTS M nfR := by
  have h : PTS M fun C : Circuit => (1, 4 * maxIn C) := (PTS.const 1).pair ((PTS.const 4).mul pts_maxIn)
  exact (h.comp pts_max).of_eq fun C => rfl

/-- The normal form of a circuit at a budget. -/
theorem pts_nfOf (d : ℕ) : PTS M (nfOf d) := (pts_outProf d).fst'.comp Prof.cnf'

/-- The flag of the profile of the output node. -/
theorem pts_outFlag (d : ℕ) : PTS M fun C : Circuit => (outProf d C).2 := (pts_outProf d).snd'

/-- The check of a gate of a circuit, with its index. -/
theorem pts_gateOKC : PTS M fun q : Circuit × ℕ =>
    gateOK q.1.n q.2 (List.getD q.1.gates q.2 Gate.dflt) := by
  have hs : PTS M fun q : Circuit × ℕ => (q.1.n, (q.2, List.getD q.1.gates q.2 Gate.dflt)) :=
    (PTS.fst.comp Circuit.n').pair (PTS.snd.pair
      (PTS.getD' (PTS.fst.comp Circuit.gates') PTS.snd Gate.dflt))
  exact (hs.comp pts_gateOK).of_eq fun q => rfl

/-- **The check of the circuit is computed in polynomial time**: there is a gate, every gate is
well formed, and the profile of the output has flag true. -/
theorem pts_wcsOKN (d : ℕ) : PTS M (wcsOKN d) := by
  have h1 : PTS M fun C : Circuit => decide (0 < C.gates.length) :=
    PTS.lt' (PTS.const 0) (Circuit.gates'.length')
  have h2 : PTS M fun C : Circuit =>
      (List.range C.gates.length).map fun i => gateOK C.n i (List.getD C.gates i Gate.dflt) :=
    (PTS.map₂ (PTS.range' (Circuit.gates'.length')) pts_gateOKC).of_eq fun C => rfl
  exact ((h1.and' (h2.comp PTS.all)).and' (pts_outFlag d)).of_eq fun C => rfl

/-- The size of the clique. -/
theorem pts_wcsK : PTS M fun q : ℕ × ℕ => wcsK q.1 q.2 := by
  unfold wcsK
  pts

/-- **The map is computed in polynomial time**, for every budget. -/
theorem pts_wcsMap (d : ℕ) : PTS M (wcsMap d) := by
  have hcnf : PTS M fun q : Circuit × ℕ => nfOf d q.1 := PTS.fst.comp (pts_nfOf d)
  have hG : PTS M fun q : Circuit × ℕ =>
      GraphCode.ofRows (matrixOf (ndescL q.2 q.1.n (nfOf d q.1).length 4 (nfR q.1) (nfOf d q.1))
        (adjD q.2 (nfOf d q.1))) := by
    have hs : PTS M fun q : Circuit × ℕ =>
        (q.2, (q.1.n, ((nfOf d q.1).length, (4, (nfR q.1, nfOf d q.1))))) :=
      PTS.snd.pair ((PTS.fst.comp Circuit.n').pair ((PTS.length' hcnf).pair
        ((PTS.const 4).pair ((PTS.fst.comp pts_nfR).pair hcnf))))
    exact (hs.comp pts_graph).of_eq fun q => rfl
  have hG' : PTS M fun q : Circuit × ℕ =>
      wcGraph q.2 (nfOf d q.1) q.1.n (nfOf d q.1).length 4 (nfR q.1) :=
    hG.recode fun q => enc_wcGraph _ _ _ _ _ _
  have hK : PTS M fun q : Circuit × ℕ => wcsK (nfOf d q.1).length q.2 :=
    ((PTS.length' hcnf).pair PTS.snd).comp pts_wcsK
  exact ((PTS.cond' (PTS.fst.comp (pts_wcsOKN d)) (hG'.pair hK)
    ((PTS.const noGraph).pair (PTS.const 1))).of_eq fun q => rfl)

/-- **The map is computable in FPT time**, for every budget: it is computed in polynomial time. -/
theorem fptComputable_wcsMap (d : ℕ) : FPTComputable M (wcs d).toParameterized (wcsMap d) :=
  FPTComputable.of_pt (pts_wcsMap d).1 PolyIn.self

/-- **The reduction from the circuits of depth at most two to Clique**, in every cost model. -/
def wcsReduction (M : CostModel) {d : ℕ} (hd : d ≤ 2) : FPTReduction M (wcs d) clique where
  map := wcsMap d
  correct := wcsMap_correct hd
  computable := fptComputable_wcsMap d
  paramBound := wcsParamBound
  param_le := wcsMap_param_le hd
  size_le := wcsMap_size_le hd

/-- **Clique is W[1]-hard as soon as every circuit problem of depth at least three reduces to
it**: the circuits of depth at most two reduce to Clique in every cost model. -/
theorem w1Hard_clique_of_three (M : CostModel)
    (h3 : ∀ d, 3 ≤ d → Nonempty (FPTReduction M (wcs d) clique)) : W1Hard M clique := by
  rw [w1Hard_iff]
  intro d
  by_cases hd : d ≤ 2
  · exact ⟨wcsReduction M hd⟩
  · exact h3 d (by omega)

end Map

end Param

end HasseTreedepth
