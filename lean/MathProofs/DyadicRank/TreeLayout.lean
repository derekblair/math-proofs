import MathProofs.DyadicRank.BatchScreen

/-! Lay the product and remainder trees out as preorder arrays with one
entry per node, and charge their memory traffic and loop control. On
each level of a tree the entries have total length at most the leaf
weight, so an array holds at most `(height+1)·weight` bits. Every access
is logged with the bit length of its entry. The traffic is the sum of
the log and the number of accesses is its length. The multiplication
and remainder charges stay those of `Batch.Rate`. -/
namespace DyadicRank.Batch

/-- Words of `b` bits that hold an entry of `B` bits. -/
def wordsFor (b B : ℕ) := (B + b - 1) / b

theorem wordsFor_le (b B : ℕ) (hb : 0 < b) : wordsFor b B ≤ B / b + 1 := by
  unfold wordsFor
  exact (Nat.div_le_div_right (by omega)).trans_eq (Nat.add_div_right B hb)

/-- Rounding every entry of a log up to whole words adds at most one word
per entry. -/
theorem wordsFor_sum (b : ℕ) (hb : 0 < b) (xs : List ℕ) :
    (xs.map (wordsFor b)).sum ≤ xs.sum / b + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h₁ := wordsFor_le b x hb
    have h₂ : x / b + xs.sum / b ≤ (x + xs.sum) / b := Nat.div_add_div_le_add_div
    omega

theorem bits_mod (x : ℕ) {q : ℕ} (hq : 0 < q) : bits (x % q) ≤ bits q :=
  bits_mono (Nat.mod_lt x hq).le

namespace ModTree

/-- One array entry per node. -/
def nodes : ModTree → ℕ
  | none => 1
  | leaf _ => 1
  | node l r => l.nodes + r.nodes + 1

/-- The node products in preorder. -/
def prods : ModTree → List ℕ
  | none => [1]
  | leaf q => [q]
  | node l r => (l.prod * r.prod) :: (l.prods ++ r.prods)

/-- The node residues in preorder, starting from the residue `x` at the root. -/
def resids : ModTree → ℕ → List ℕ
  | none, x => [x]
  | leaf _, x => [x]
  | node l r, x => x :: (l.resids (x % l.prod) ++ r.resids (x % r.prod))

theorem length_prods (t : ModTree) : t.prods.length = t.nodes := by
  induction t with
  | none => rfl
  | leaf q => rfl
  | node l r hl hr => simp only [prods, nodes, List.length_cons, List.length_append, hl, hr]

theorem length_resids (t : ModTree) (x : ℕ) : (t.resids x).length = t.nodes := by
  induction t generalizing x with
  | none => rfl
  | leaf q => rfl
  | node l r hl hr => simp only [resids, nodes, List.length_cons, List.length_append, hl, hr]

/-- Each array holds at most `(height+1)·weight` bits. -/
theorem prods_bits (t : ModTree) : (t.prods.map bits).sum ≤ (t.height + 1) * t.weight := by
  induction t with
  | none => decide
  | leaf q => simp [prods, height, weight]
  | node l r hl hr =>
    have hb : bits (l.prod * r.prod) ≤ l.weight + r.weight :=
      (bits_mul _ _).trans (Nat.add_le_add (bits_prod l) (bits_prod r))
    have h₁ : (l.height + 1) * l.weight ≤ (max l.height r.height + 1) * l.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have h₂ : (r.height + 1) * r.weight ≤ (max l.height r.height + 1) * r.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (max l.height r.height + 1 + 1) * (l.weight + r.weight) =
        (max l.height r.height + 1) * l.weight + (max l.height r.height + 1) * r.weight +
          (l.weight + r.weight) := by ring
    simp only [prods, height, weight, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    rw [e]
    omega

theorem resids_bits (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (x : ℕ) (hx : x < t.prod) :
    ((t.resids x).map bits).sum ≤ (t.height + 1) * t.weight := by
  induction t generalizing x with
  | none =>
    obtain rfl : x = 0 := by simpa [prod] using hx
    decide
  | leaf q =>
    have := bits_mono (show x ≤ q from hx.le)
    simpa [resids, height, weight] using this
  | node l r hl hr =>
    simp only [toList, List.mem_append] at h
    have h₁ : ∀ q ∈ l.toList, 0 < q := fun q hq => h q (Or.inl hq)
    have h₂ : ∀ q ∈ r.toList, 0 < q := fun q hq => h q (Or.inr hq)
    have il := hl h₁ (x % l.prod) (Nat.mod_lt _ (prod_pos l h₁))
    have ir := hr h₂ (x % r.prod) (Nat.mod_lt _ (prod_pos r h₂))
    have hb : bits x ≤ l.weight + r.weight :=
      (bits_mono hx.le).trans ((bits_mul _ _).trans (Nat.add_le_add (bits_prod l) (bits_prod r)))
    have h₃ : (l.height + 1) * l.weight ≤ (max l.height r.height + 1) * l.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have h₄ : (r.height + 1) * r.weight ≤ (max l.height r.height + 1) * r.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (max l.height r.height + 1 + 1) * (l.weight + r.weight) =
        (max l.height r.height + 1) * l.weight + (max l.height r.height + 1) * r.weight +
          (l.weight + r.weight) := by ring
    simp only [resids, height, weight, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    rw [e]
    omega

/-- Bit lengths of the entries accessed while forming the products, in
order. A leaf copies its modulus into its slot and the empty tree writes
the product one. A node reads both child products and writes its own. -/
def buildLog : ModTree → List ℕ
  | none => [1]
  | leaf q => [bits q]
  | node l r => l.buildLog ++ r.buildLog ++ [bits l.prod, bits r.prod, bits (l.prod * r.prod)]

/-- Accesses of the descent from the residue `x`. A node reads its
residue and both child products and writes the two child residues.
Every leaf residue is read once. -/
def descentLog : ModTree → ℕ → List ℕ
  | none, _ => []
  | leaf _, x => [bits x]
  | node l r, x =>
    [bits x, bits l.prod, bits r.prod, bits (x % l.prod), bits (x % r.prod)] ++
      (l.descentLog (x % l.prod) ++ r.descentLog (x % r.prod))

theorem buildLog_sum (t : ModTree) : t.buildLog.sum ≤ (2 * t.height + 1) * t.weight := by
  induction t with
  | none => decide
  | leaf q => simp [buildLog, height, weight]
  | node l r hl hr =>
    have hp := Nat.add_le_add (bits_prod l) (bits_prod r)
    have hb : bits (l.prod * r.prod) ≤ l.weight + r.weight := (bits_mul _ _).trans hp
    have h₁ : (2 * l.height + 1) * l.weight ≤ (2 * max l.height r.height + 1) * l.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have h₂ : (2 * r.height + 1) * r.weight ≤ (2 * max l.height r.height + 1) * r.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (2 * (max l.height r.height + 1) + 1) * (l.weight + r.weight) =
        (2 * max l.height r.height + 1) * l.weight + (2 * max l.height r.height + 1) * r.weight +
          2 * (l.weight + r.weight) := by ring
    simp only [buildLog, height, weight, List.sum_append, List.sum_cons, List.sum_nil]
    rw [e]
    omega

theorem buildLog_length (t : ModTree) : t.buildLog.length ≤ 3 * t.nodes := by
  induction t with
  | none => decide
  | leaf q => simp [buildLog, nodes]
  | node l r hl hr =>
    simp only [buildLog, nodes, List.length_append, List.length_cons, List.length_nil]
    omega

theorem descentLog_sum (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (x : ℕ) (hx : x < t.prod) :
    (t.descentLog x).sum ≤ (3 * t.height + 1) * t.weight := by
  induction t generalizing x with
  | none => exact Nat.zero_le _
  | leaf q =>
    have := bits_mono (show x ≤ q from hx.le)
    simpa [descentLog, height, weight] using this
  | node l r hl hr =>
    simp only [toList, List.mem_append] at h
    have h₁ : ∀ q ∈ l.toList, 0 < q := fun q hq => h q (Or.inl hq)
    have h₂ : ∀ q ∈ r.toList, 0 < q := fun q hq => h q (Or.inr hq)
    have pl := prod_pos l h₁
    have pr := prod_pos r h₂
    have il := hl h₁ (x % l.prod) (Nat.mod_lt _ pl)
    have ir := hr h₂ (x % r.prod) (Nat.mod_lt _ pr)
    have bl := bits_prod l
    have br := bits_prod r
    have hb : bits x ≤ l.weight + r.weight :=
      (bits_mono hx.le).trans ((bits_mul _ _).trans (Nat.add_le_add bl br))
    have ml := bits_mod x pl
    have mr := bits_mod x pr
    have h₃ : (3 * l.height + 1) * l.weight ≤ (3 * max l.height r.height + 1) * l.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have h₄ : (3 * r.height + 1) * r.weight ≤ (3 * max l.height r.height + 1) * r.weight :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (3 * (max l.height r.height + 1) + 1) * (l.weight + r.weight) =
        (3 * max l.height r.height + 1) * l.weight + (3 * max l.height r.height + 1) * r.weight +
          3 * (l.weight + r.weight) := by ring
    simp only [descentLog, height, weight, List.sum_append, List.sum_cons, List.sum_nil]
    rw [e]
    omega

theorem descentLog_length (t : ModTree) (x : ℕ) : (t.descentLog x).length ≤ 5 * t.nodes := by
  induction t generalizing x with
  | none => exact Nat.zero_le _
  | leaf q => simp [descentLog, nodes]
  | node l r hl hr =>
    have := hl (x % l.prod)
    have := hr (x % r.prod)
    simp only [descentLog, nodes, List.length_append, List.length_cons, List.length_nil]
    omega

/-- All accesses of one reduction of `y`: forming the products, reducing
`y` modulo the root and the descent. -/
def accessLog (t : ModTree) (y : ℕ) :=
  t.buildLog ++ [bits y, bits t.prod, bits (y % t.prod)] ++ t.descentLog (y % t.prod)

theorem accessLog_sum (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (y : ℕ) :
    (t.accessLog y).sum ≤ bits y + (5 * t.height + 4) * t.weight := by
  have hp := prod_pos t h
  have h₁ := buildLog_sum t
  have h₂ := descentLog_sum t h (y % t.prod) (Nat.mod_lt _ hp)
  have h₃ := bits_prod t
  have h₄ := bits_mod y hp
  have e : (5 * t.height + 4) * t.weight =
      (2 * t.height + 1) * t.weight + (3 * t.height + 1) * t.weight + 2 * t.weight := by ring
  simp only [accessLog, List.sum_append, List.sum_cons, List.sum_nil]
  rw [e]
  omega

theorem accessLog_length (t : ModTree) (y : ℕ) : (t.accessLog y).length ≤ 8 * t.nodes + 3 := by
  have := buildLog_length t
  have := descentLog_length t (y % t.prod)
  simp only [accessLog, List.length_append, List.length_cons, List.length_nil]
  omega

end ModTree

theorem balanced_nodes (l : List ℕ) : (balanced l).nodes + 1 = 2 * max l.length 1 := by
  induction l using balanced.induct with
  | case1 => rw [balanced]; rfl
  | case2 q => rw [balanced]; rfl
  | case3 a b t ih₁ ih₂ =>
    rw [balanced, ModTree.nodes]
    simp only [List.length_cons, List.length_take, List.length_drop] at ih₁ ih₂ ⊢
    omega

/-- Offsets into an array of at most `(height+1)·weight` bits, with the
balanced height bound. -/
def address (l : List ℕ) := bits ((Nat.clog 2 l.length + 1) * ((l.map bits).sum + 1))

/-- The reduction of `remainders` with all layout charges: products and
remainders through `M`, one unit per bit of every accessed entry plus
the address of the access, and one control step per entry per phase
and for the root. -/
def laidCost (M : ℕ → ℕ) (l : List ℕ) (y : ℕ) :=
  let t := balanced l
  t.cost M y + ((t.accessLog y).sum + address l * (t.accessLog y).length) + (2 * t.nodes + 1)

theorem laidCost_le {M : ℕ → ℕ} (hM : Rate M) (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    let c := Nat.clog 2 l.length
    let w := (l.map bits).sum + 1
    (remainders M l y).1 = l.map (y % ·) ∧
    laidCost M l y ≤ M (bits y + w) + 3 * c * M (2 * w) +
      (bits y + (5 * c + 4) * w + address l * (16 * max l.length 1)) + 4 * max l.length 1 := by
  intro c w
  obtain ⟨h₁, h₂⟩ := remainders_spec hM l h y
  refine ⟨h₁, ?_⟩
  have ht := balanced_toList l
  have hp : ∀ q ∈ (balanced l).toList, 0 < q := by rw [ht]; exact h
  have hh := balanced_height l
  have hw := balanced_weight_le l
  have hn := balanced_nodes l
  have hs := ModTree.accessLog_sum (balanced l) hp y
  have hc : (balanced l).cost M y ≤ M (bits y + w) + 3 * c * M (2 * w) := h₂
  have hm : (5 * (balanced l).height + 4) * (balanced l).weight ≤ (5 * c + 4) * w :=
    Nat.mul_le_mul (by omega) hw
  have hl := ModTree.accessLog_length (balanced l) y
  have ha : address l * ((balanced l).accessLog y).length ≤ address l * (16 * max l.length 1) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold laidCost
  dsimp only
  omega

/-- Word counts of the layout for `b`-bit words: each array and the
traffic in words, padding every entry to whole words. -/
theorem laid_words (b : ℕ) (hb : 0 < b) (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    let t := balanced l
    let c := Nat.clog 2 l.length
    let w := (l.map bits).sum + 1
    ((t.prods.map bits).map (wordsFor b)).sum ≤ (c + 1) * w / b + 2 * max l.length 1 ∧
    (((t.resids (y % t.prod)).map bits).map (wordsFor b)).sum ≤
      (c + 1) * w / b + 2 * max l.length 1 ∧
    ((t.accessLog y).map (wordsFor b)).sum ≤ (bits y + (5 * c + 4) * w) / b + 16 * max l.length 1 := by
  intro t c w
  have ht := balanced_toList l
  have hp : ∀ q ∈ t.toList, 0 < q := by rw [ht]; exact h
  have hh : t.height ≤ c := balanced_height l
  have hw : t.weight ≤ w := balanced_weight_le l
  have hn : t.nodes + 1 = 2 * max l.length 1 := balanced_nodes l
  have hd : ∀ {x y : ℕ}, x ≤ y → x / b ≤ y / b := fun h => Nat.div_le_div_right h
  have hlev : (t.height + 1) * t.weight ≤ (c + 1) * w := Nat.mul_le_mul (by omega) hw
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := wordsFor_sum b hb (t.prods.map bits)
    have h₂ := hd ((ModTree.prods_bits t).trans hlev)
    rw [List.length_map, ModTree.length_prods] at h₁
    omega
  · have h₁ := wordsFor_sum b hb ((t.resids (y % t.prod)).map bits)
    have h₂ := hd ((ModTree.resids_bits t hp (y % t.prod)
      (Nat.mod_lt _ (ModTree.prod_pos t hp))).trans hlev)
    rw [List.length_map, ModTree.length_resids] at h₁
    omega
  · have h₁ := wordsFor_sum b hb (t.accessLog y)
    have hm : (5 * t.height + 4) * t.weight ≤ (5 * c + 4) * w := Nat.mul_le_mul (by omega) hw
    have h₂ := hd ((ModTree.accessLog_sum t hp y).trans (Nat.add_le_add_left hm _))
    have h₃ := ModTree.accessLog_length t y
    omega

end DyadicRank.Batch

namespace DyadicRank.PrimeTable
open Batch

/-- The tree screen charged with the layout, traffic and control of
`Batch.laidCost` in place of the arithmetic of `Batch.remainders` alone. -/
def laid (μ : ℕ → ℕ) (D k : ℕ) :=
  let N := limitFor D k
  let z := enumerate N
  let t := remainders μ z.1 D
  ((survivors z.1 t.1).take k, z.2 + laidCost μ z.1 D + (z.1.map bits).sum)

/-- The bound at search limit `N`, with `T = tableBits N`. -/
def laidColumns (μ : ℕ → ℕ) (D N : ℕ) :=
  batchColumns μ D N +
    (bits D + (5 * Nat.clog 2 (N+1) + 4) * tableBits N +
      16 * (N+1) * bits ((Nat.clog 2 (N+1) + 1) * tableBits N) + 4 * (N+1))

theorem laid_spec {μ : ℕ → ℕ} (hμ : Rate μ) (D k : ℕ) :
    let N := limitFor D k
    (laid μ D k).1 = primes D k ∧ (laid μ D k).2 ≤ searchColumns N + laidColumns μ D N := by
  intro N
  obtain ⟨he, hc⟩ := enumerate_eq N
  obtain ⟨hr, hl⟩ := laidCost_le hμ (scan N) (fun q hq => (scan_pos N q hq).1) D
  have hs := scan_bits N
  have hn := scan_length N
  have hk : Nat.clog 2 (scan N).length ≤ Nat.clog 2 (N+1) := Nat.clog_mono_right 2 hn
  constructor
  · change (survivors (enumerate N).1 (remainders μ (enumerate N).1 D).1).take k = _
    rw [he, hr, survivors_eq]
    exact congrArg (List.take k) (filtered D k)
  · change (enumerate N).2 + laidCost μ (enumerate N).1 D + ((enumerate N).1.map bits).sum ≤ _
    rw [he]
    have hl' : laidCost μ (scan N) D ≤ μ (bits D + (((scan N).map bits).sum + 1)) +
        3 * Nat.clog 2 (scan N).length * μ (2 * (((scan N).map bits).sum + 1)) +
        (bits D + (5 * Nat.clog 2 (scan N).length + 4) * (((scan N).map bits).sum + 1) +
          address (scan N) * (16 * max (scan N).length 1)) + 4 * max (scan N).length 1 := hl
    have hw : ((scan N).map bits).sum + 1 ≤ tableBits N := by unfold tableBits; omega
    have hmax : max (scan N).length 1 ≤ N+1 := max_le hn (by omega)
    have m₁ : μ (bits D + (((scan N).map bits).sum + 1)) ≤ μ (bits D + tableBits N) :=
      hμ.mono (by omega)
    have m₂ : 3 * Nat.clog 2 (scan N).length * μ (2 * (((scan N).map bits).sum + 1)) ≤
        3 * Nat.clog 2 (N+1) * μ (2 * tableBits N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (hμ.mono (by omega))
    have m₃ : (5 * Nat.clog 2 (scan N).length + 4) * (((scan N).map bits).sum + 1) ≤
        (5 * Nat.clog 2 (N+1) + 4) * tableBits N :=
      Nat.mul_le_mul (by omega) hw
    have m₄ : address (scan N) * (16 * max (scan N).length 1) ≤
        16 * (N+1) * bits ((Nat.clog 2 (N+1) + 1) * tableBits N) := by
      have ha : address (scan N) ≤ bits ((Nat.clog 2 (N+1) + 1) * tableBits N) :=
        bits_mono (Nat.mul_le_mul (by omega) hw)
      calc address (scan N) * (16 * max (scan N).length 1)
          ≤ bits ((Nat.clog 2 (N+1) + 1) * tableBits N) * (16 * (N+1)) :=
            Nat.mul_le_mul ha (by omega)
        _ = 16 * (N+1) * bits ((Nat.clog 2 (N+1) + 1) * tableBits N) := by ring
    unfold laidColumns batchColumns searchColumns
    omega

/-- With the quasi-linear charge the screen, its layout, traffic and
control stay quasi-linear in the bit length of `D` plus the table size. -/
theorem laid_quasi (D N : ℕ) :
    let X := bits D + 2 * tableBits N
    laidColumns (fun x => x * (Nat.clog 2 x + 1)) D N ≤
      (8 * Nat.clog 2 (N+1) + 43) * (X * (Nat.clog 2 X + 1)) := by
  have hb : batchColumns (fun x => x * (Nat.clog 2 x + 1)) D N ≤
      (3 * Nat.clog 2 (N+1) + 2) * ((bits D + 2 * tableBits N) *
        (Nat.clog 2 (bits D + 2 * tableBits N) + 1)) := batch_quasi D N
  have hT : 1 ≤ tableBits N := by unfold tableBits; omega
  have hN : N + 1 ≤ tableBits N := by
    unfold tableBits
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · decide
    · have h₁ : 1 ≤ bits N := by
        by_contra h₀
        have := lt_two_pow N
        rw [show bits N = 0 by omega] at this
        omega
      have := Nat.mul_le_mul_left (N+1) h₁
      omega
  have hc : Nat.clog 2 (N+1) ≤ N + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  show batchColumns _ D N + (bits D + (5 * Nat.clog 2 (N+1) + 4) * tableBits N +
      16 * (N+1) * bits ((Nat.clog 2 (N+1) + 1) * tableBits N) + 4 * (N+1)) ≤
    (8 * Nat.clog 2 (N+1) + 43) * ((bits D + 2 * tableBits N) *
      (Nat.clog 2 (bits D + 2 * tableBits N) + 1))
  generalize Nat.clog 2 (N+1) = c at hb hc ⊢
  generalize hX : bits D + 2 * tableBits N = X at hb ⊢
  generalize tableBits N = T at hb hT hN hX ⊢
  have hq : X ≤ X * (Nat.clog 2 X + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hbits : bits X ≤ Nat.clog 2 X + 1 := by
    apply bits_le
    have h₁ := Nat.le_pow_clog (show 1 < 2 by decide) X
    have h₂ : 1 ≤ 2 ^ Nat.clog 2 X := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have ha : bits ((c + 1) * T) ≤ 2 * (Nat.clog 2 X + 1) := by
    have h₁ : (c + 1) * T ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    exact (bits_mono h₁).trans ((bits_mul X X).trans (by omega))
  have h₁ : bits D + (5 * c + 4) * T ≤ (5 * c + 5) * (X * (Nat.clog 2 X + 1)) := by
    have : bits D + (5 * c + 4) * T ≤ (5 * c + 5) * X := by
      rw [← hX]
      nlinarith [Nat.zero_le (c * bits D), Nat.zero_le (c * T)]
    exact this.trans (Nat.mul_le_mul_left _ hq)
  have h₂ : 16 * (N+1) * bits ((c + 1) * T) ≤ 32 * (X * (Nat.clog 2 X + 1)) := by
    calc 16 * (N+1) * bits ((c + 1) * T) ≤ 16 * X * (2 * (Nat.clog 2 X + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ha
      _ = 32 * (X * (Nat.clog 2 X + 1)) := by ring
  have h₃ : 4 * (N+1) ≤ 4 * (X * (Nat.clog 2 X + 1)) :=
    Nat.mul_le_mul_left _ ((show N + 1 ≤ X by omega).trans hq)
  have e : (8 * c + 43) * (X * (Nat.clog 2 X + 1)) =
      (3 * c + 2) * (X * (Nat.clog 2 X + 1)) + (5 * c + 5) * (X * (Nat.clog 2 X + 1)) +
        32 * (X * (Nat.clog 2 X + 1)) + 4 * (X * (Nat.clog 2 X + 1)) := by ring
  rw [e]
  omega

/-- The tree screen with layout, traffic and control charges. -/
def laidTree {μ : ℕ → ℕ} (hμ : Rate μ) : Screening := ⟨laid μ, laidColumns μ, laid_spec hμ⟩

end DyadicRank.PrimeTable
