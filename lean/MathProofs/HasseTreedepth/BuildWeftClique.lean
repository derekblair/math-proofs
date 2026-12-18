import MathProofs.HasseTreedepth.WeftReduction

/-!
# The reduction from depth-two circuits to Clique in polynomial time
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




end Param

end HasseTreedepth
