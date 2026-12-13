module

/-!
# D6.CNFCore_D6

Pure-`Init` (zero Mathlib) CNF definitions, variable numbering, `Stage 3b+` leaf
types, canonical `cnfD6Gen` clause emission, and structural `ValidCNF` proofs.
Matches `STRC6/d6sat/tools/d6_serializer.py` in clause order and numbering.
-/

namespace D6

@[expose] public section

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev C6Tuple := Nat × Nat × Nat × Nat × Nat × Nat

def negLit (l : Lit) : Lit := -l

def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if 0 < l then a l.natAbs else !(a l.natAbs)

def evalClause (a : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit a)

def evalCNF (a : Nat → Bool) (f : CNF) : Bool :=
  f.all (evalClause a)

def ValidLit (maxVar : Nat) (l : Lit) : Prop :=
  l ≠ 0 ∧ l.natAbs ≤ maxVar

def ValidCNF (maxVar : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, c ≠ [] ∧ ∀ l ∈ c, ValidLit maxVar l

def ValidLitLt (top : Nat) (l : Lit) : Prop :=
  l ≠ 0 ∧ l.natAbs < top

def ValidCNFLt (top : Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, c ≠ [] ∧ ∀ l ∈ c, ValidLitLt top l

theorem ValidCNFLt.toValidCNF {top : Nat} {f : CNF} (htop : 0 < top)
    (hf : ValidCNFLt top f) : ValidCNF (top - 1) f := by
  intro c hc
  obtain ⟨hne, hl⟩ := hf c hc
  refine ⟨hne, fun l hlmem => ?_⟩
  obtain ⟨hl0, hlt⟩ := hl l hlmem
  exact ⟨hl0, by omega⟩

theorem ValidCNFLt.mono {top₁ top₂ : Nat} {f : CNF} (h : top₁ ≤ top₂)
    (hf : ValidCNFLt top₁ f) : ValidCNFLt top₂ f := by
  intro c hc
  obtain ⟨hne, hl⟩ := hf c hc
  exact ⟨hne, fun l hlmem =>
    let ⟨hl0, hlt⟩ := hl l hlmem
    ⟨hl0, Nat.lt_of_lt_of_le hlt h⟩⟩

theorem ValidCNFLt.append {top : Nat} {f g : CNF}
    (hf : ValidCNFLt top f) (hg : ValidCNFLt top g) : ValidCNFLt top (f ++ g) := by
  intro c hc
  cases List.mem_append.mp hc with
  | inl hc1 => exact hf c hc1
  | inr hc2 => exact hg c hc2

def countTrue (a : Nat → Bool) (xs : List Lit) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if evalLit a x then 1 else 0) + countTrue a rest

def eVar (n u v : Nat) : Nat :=
  if u < v then u * n + v + 1 else v * n + u + 1

def cVar (n u v : Nat) : Nat :=
  n * n + eVar n u v

def eLit (n u v : Nat) : Lit := Int.ofNat (eVar n u v)
def cLit (n u v : Nat) : Lit := Int.ofNat (cVar n u v)
def baseTop (n : Nat) : Nat := 2 * n * n + 1

theorem baseTop_eq (n : Nat) : baseTop n = n * n + n * n + 1 := by
  unfold baseTop
  rw [Nat.two_mul, Nat.add_mul]

theorem eVar_pos (n u v : Nat) : 0 < eVar n u v := by
  unfold eVar
  split <;> omega

theorem cVar_pos (n u v : Nat) : 0 < cVar n u v := by
  unfold cVar
  have := eVar_pos n u v
  omega

private theorem mul_add_lt_sq {n a b : Nat} (ha : a < n) (hb : b < n) :
    a * n + b + 1 ≤ n * n := by
  have h1 : a + 1 ≤ n := ha
  have h2 : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  rw [Nat.succ_mul] at h2
  omega

theorem eVar_le (n u v : Nat) (hu : u < n) (hv : v < n) : eVar n u v ≤ n * n := by
  unfold eVar
  split
  · exact mul_add_lt_sq hu hv
  · exact mul_add_lt_sq hv hu

theorem cVar_le (n u v : Nat) (hu : u < n) (hv : v < n) : cVar n u v ≤ n * n + n * n := by
  unfold cVar
  have he := eVar_le n u v hu hv
  omega

private theorem validLitLt_ofNat {x top : Nat} (hx : 0 < x) (hlt : x < top) :
    ValidLitLt top (Int.ofNat x) := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h
    exact Nat.lt_irrefl 0 hx
  · change x < top
    exact hlt

theorem eLit_valid (n u v top : Nat) (hu : u < n) (hv : v < n)
    (htop : baseTop n ≤ top) : ValidLitLt top (eLit n u v) := by
  have hp := eVar_pos n u v
  have hle := eVar_le n u v hu hv
  have hbt := baseTop_eq n
  exact validLitLt_ofNat hp (by omega)

theorem validLit_neg {top : Nat} {l : Lit} (h : ValidLitLt top l) : ValidLitLt top (-l) :=
  ⟨Int.neg_ne_zero.mpr h.1, by simpa [Int.natAbs_neg] using h.2⟩

theorem neg_eLit_valid (n u v top : Nat) (hu : u < n) (hv : v < n)
    (htop : baseTop n ≤ top) : ValidLitLt top (-eLit n u v) :=
  validLit_neg (eLit_valid n u v top hu hv htop)

theorem cLit_valid (n u v top : Nat) (hu : u < n) (hv : v < n)
    (htop : baseTop n ≤ top) : ValidLitLt top (cLit n u v) := by
  have hp := cVar_pos n u v
  have hle := cVar_le n u v hu hv
  have hbt := baseTop_eq n
  exact validLitLt_ofNat hp (by omega)

theorem neg_cLit_valid (n u v top : Nat) (hu : u < n) (hv : v < n)
    (htop : baseTop n ≤ top) : ValidLitLt top (-cLit n u v) :=
  validLit_neg (cLit_valid n u v top hu hv htop)

def cpairs (n r0 : Nat) : List (Nat × Nat) :=
  (List.range r0).flatMap fun u =>
    (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)

theorem mem_cpairs {n r0 u v : Nat} (h : (u, v) ∈ cpairs n r0) :
    u < r0 ∧ u < v ∧ v < n := by
  simp only [cpairs, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨u', hu', d, hd, heq⟩ := h
  injection heq with h1 h2
  subst h1; subst h2
  omega

theorem mem_cpairs_iff {n r0 u v : Nat} :
    (u, v) ∈ cpairs n r0 ↔ u < r0 ∧ u < v ∧ v < n := by
  constructor
  · exact mem_cpairs
  · rintro ⟨hu, huv, hvn⟩
    simp only [cpairs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨u, hu, v - (u + 1), by omega, ?_⟩
    exact Prod.ext rfl (by omega)

def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ orderedPairs xs

theorem mem_orderedPairs {α : Type} {xs : List α} {a b : α}
    (h : (a, b) ∈ orderedPairs xs) : a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => simp [orderedPairs] at h
  | cons x rest ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map] at h
    cases h with
    | inl h1 =>
      obtain ⟨y, hy, heq⟩ := h1
      injection heq with h1' h2'
      subst h1'; subst h2'
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
    | inr h2 =>
      obtain ⟨ha, hb⟩ := ih h2
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

def coreClauses (n r0 : Nat) : CNF :=
  let cp := cpairs n r0
  [[eLit n 0 1], [cLit n 0 1]] ++
  ((List.range (r0 - 2)).map fun s => [eLit n 0 (2 + s), eLit n 1 (2 + s)]) ++
  ((List.range (n - r0)).flatMap fun o => [[-eLit n 0 (r0 + o)], [-eLit n 1 (r0 + o)]]) ++
  (cp.map fun (u, v) => [-cLit n u v, eLit n u v]) ++
  ((List.range (n - r0)).map fun o =>
    (List.range (r0 - 2)).map fun s => cLit n (2 + s) (r0 + o)) ++
  ((List.range (r0 - 2)).map fun s =>
    ((List.range n).filter fun w => w != 2 + s).map fun w => cLit n (2 + s) w) ++
  ((orderedPairs cp).filterMap fun ((a, b), (x, y)) =>
    if a != x && a != y && b != x && b != y then
      some [-cLit n a b, -cLit n x y, eLit n a x, eLit n a y, eLit n b x, eLit n b y]
    else none) ++
  ((List.range (r0 - 3)).flatMap fun s =>
    [ [eLit n 0 (2 + s), -eLit n 0 (3 + s)],
      [-eLit n 0 (2 + s), -eLit n 0 (3 + s), eLit n 1 (2 + s), -eLit n 1 (3 + s)] ])

private theorem valid_pair_aux {top : Nat} {a b : Lit}
    (ha : ValidLitLt top a) (hb : ValidLitLt top b) :
    [a, b] ≠ [] ∧ ∀ l ∈ ([a, b] : Clause), ValidLitLt top l := by
  refine ⟨by simp, fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

theorem coreClauses_valid {n r0 top : Nat} (hr0 : 3 ≤ r0) (hle : r0 ≤ n)
    (htop : baseTop n ≤ top) : ValidCNFLt top (coreClauses n r0) := by
  have hn3 : 3 ≤ n := Nat.le_trans hr0 hle
  unfold coreClauses
  refine ValidCNFLt.append (ValidCNFLt.append (ValidCNFLt.append (ValidCNFLt.append
    (ValidCNFLt.append (ValidCNFLt.append (ValidCNFLt.append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact eLit_valid n 0 1 top (by omega) (by omega) htop⟩
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact cLit_valid n 0 1 top (by omega) (by omega) htop⟩
  · intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    exact valid_pair_aux (eLit_valid n 0 (2 + s) top (by omega) (by omega) htop)
      (eLit_valid n 1 (2 + s) top (by omega) (by omega) htop)
  · intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨o, ho, hc2⟩ := hc
    rcases hc2 with rfl | rfl
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact neg_eLit_valid n 0 (r0 + o) top (by omega) (by omega) htop⟩
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact neg_eLit_valid n 1 (r0 + o) top (by omega) (by omega) htop⟩
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨⟨u, v⟩, hcp, rfl⟩ := hc
    obtain ⟨hu, huv, hv⟩ := mem_cpairs hcp
    exact valid_pair_aux (neg_cLit_valid n u v top (by omega) hv htop)
      (eLit_valid n u v top (by omega) hv htop)
  · intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨o, ho, rfl⟩ := hc
    refine ⟨?_, fun l hl => ?_⟩
    · intro heq
      have : (0 : Nat) ∈ List.range (r0 - 2) := List.mem_range.mpr (by omega)
      have h0 : cLit n (2 + 0) (r0 + o) ∈ List.map (fun s => cLit n (2 + s) (r0 + o)) (List.range (r0 - 2)) :=
        List.mem_map.mpr ⟨0, this, rfl⟩
      rw [heq] at h0
      simp at h0
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨s, hs, rfl⟩ := hl
      exact cLit_valid n (2 + s) (r0 + o) top (by omega) (by omega) htop
  · intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    refine ⟨?_, fun l hl => ?_⟩
    · intro heq
      have h0mem : 0 ∈ (List.range n).filter (fun w => w != 2 + s) := by
        simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
        exact ⟨by omega, by omega⟩
      have hc0 : cLit n (2 + s) 0 ∈
          ((List.range n).filter fun w => w != 2 + s).map (fun w => cLit n (2 + s) w) :=
        List.mem_map.mpr ⟨0, h0mem, rfl⟩
      rw [heq] at hc0
      simp at hc0
    · simp only [List.mem_map, List.mem_filter, List.mem_range] at hl
      obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hl
      exact cLit_valid n (2 + s) w top (by omega) hw htop
  · intro c hc
    simp only [List.mem_filterMap] at hc
    obtain ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hp, hopt⟩ := hc
    obtain ⟨hcp1, hcp2⟩ := mem_orderedPairs hp
    obtain ⟨ha, _, hb⟩ := mem_cpairs hcp1
    obtain ⟨hx, _, hy⟩ := mem_cpairs hcp2
    split at hopt
    · simp only [Option.some.injEq] at hopt
      subst hopt
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact neg_cLit_valid n a b top (by omega) hb htop
      · exact neg_cLit_valid n x y top (by omega) hy htop
      · exact eLit_valid n a x top (by omega) (by omega) htop
      · exact eLit_valid n a y top (by omega) hy htop
      · exact eLit_valid n b x top hb (by omega) htop
      · exact eLit_valid n b y top hb hy htop
    · contradiction
  · intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨s, hs, hc2⟩ := hc
    rcases hc2 with rfl | rfl
    · exact valid_pair_aux (eLit_valid n 0 (2 + s) top (by omega) (by omega) htop)
        (neg_eLit_valid n 0 (3 + s) top (by omega) (by omega) htop)
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact neg_eLit_valid n 0 (2 + s) top (by omega) (by omega) htop
      · exact neg_eLit_valid n 0 (3 + s) top (by omega) (by omega) htop
      · exact eLit_valid n 1 (2 + s) top (by omega) (by omega) htop
      · exact neg_eLit_valid n 1 (3 + s) top (by omega) (by omega) htop

def seqVarLit (base k r c : Nat) : Lit :=
  Int.ofNat (base + r * k + c)

private theorem seqVarLit_valid {base k m r c : Nat} (hbase : 0 < base) (_hk : 0 < k)
    (hr : r + 1 < m) (hc : c < k) :
    ValidLitLt (base + (m - 1) * k) (seqVarLit base k r c) := by
  have h1 : r + 1 ≤ m - 1 := by omega
  have h2 : (r + 1) * k ≤ (m - 1) * k := Nat.mul_le_mul_right k h1
  rw [Nat.succ_mul] at h2
  have hlt : base + r * k + c < base + (m - 1) * k := by omega
  exact validLitLt_ofNat (by omega) hlt

private theorem seqVarLit_valid_le {base k m r c : Nat} (hbase : 0 < base) (_hk : 0 < k)
    (hr : r < m) (hc : c < k) :
    ValidLitLt (base + m * k) (seqVarLit base k r c) := by
  have h1 : r + 1 ≤ m := hr
  have h2 : (r + 1) * k ≤ m * k := Nat.mul_le_mul_right k h1
  rw [Nat.succ_mul] at h2
  have hlt : base + r * k + c < base + m * k := by omega
  exact validLitLt_ofNat (by omega) hlt

def atMostSeqStep (base k m i : Nat) (l : Lit) : CNF :=
  (if i + 1 < m then [[-l, seqVarLit base k i 0]] else []) ++
  (if 0 < i ∧ i + 1 < m then
    ((List.range k).map fun j => [-seqVarLit base k (i - 1) j, seqVarLit base k i j]) ++
    ((List.range (k - 1)).map fun j => [-l, -seqVarLit base k (i - 1) j, seqVarLit base k i (j + 1)])
   else []) ++
  (if 0 < i then [[-l, -seqVarLit base k (i - 1) (k - 1)]] else [])

def atMostSeq (lits : List Lit) (k base : Nat) : CNF × Nat :=
  if lits.length ≤ k then ([], base)
  else if k == 0 then (lits.map fun l => [-l], base)
  else
    (((List.range lits.length).zip lits).flatMap fun (i, l) =>
        atMostSeqStep base k lits.length i l,
      base + (lits.length - 1) * k)

theorem atMostSeq_top_le (lits : List Lit) (k base : Nat) :
    base ≤ (atMostSeq lits k base).2 := by
  unfold atMostSeq
  split
  · exact Nat.le_refl base
  · split
    · exact Nat.le_refl base
    · exact Nat.le_add_right base _

theorem atMostSeq_valid {lits : List Lit} {k base : Nat} (hbase : 0 < base)
    (hlits : ∀ l ∈ lits, ValidLitLt base l) :
    ValidCNFLt (atMostSeq lits k base).2 (atMostSeq lits k base).1 := by
  unfold atMostSeq
  split
  · intro c hc; simp at hc
  · rename_i hmk
    split
    · intro c hc
      simp only [List.mem_map] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      exact ⟨by simp, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact validLit_neg (hlits l hl)⟩
    · rename_i hk0
      have hk : 0 < k := by
        cases k with
        | zero => simp at hk0
        | succ k' => exact Nat.succ_pos k'
      let m := lits.length
      let top := base + (m - 1) * k
      have hbase_top : base ≤ top := Nat.le_add_right base _
      intro c hc
      simp only [List.mem_flatMap] at hc
      obtain ⟨⟨i, l⟩, hil, hcstep⟩ := hc
      have hi : i < m := List.mem_range.mp (List.of_mem_zip hil).1
      have hl_mem : l ∈ lits := (List.of_mem_zip hil).2
      have hlv : ValidLitLt top l := by
        obtain ⟨hl0, hlt⟩ := hlits l hl_mem
        exact ⟨hl0, Nat.lt_of_lt_of_le hlt hbase_top⟩
      unfold atMostSeqStep at hcstep
      simp only [List.mem_append] at hcstep
      rcases hcstep with (h1 | h2) | h3
      · split at h1
        · rename_i him
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          subst h1
          exact valid_pair_aux (validLit_neg hlv) (seqVarLit_valid hbase hk him hk)
        · simp at h1
      · split at h2
        · rename_i hmid
          simp only [List.mem_append, List.mem_map, List.mem_range] at h2
          rcases h2 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact valid_pair_aux
              (validLit_neg (seqVarLit_valid hbase hk (by omega) hj))
              (seqVarLit_valid hbase hk hmid.2 hj)
          · refine ⟨by simp, fun x hx => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact validLit_neg hlv
            · exact validLit_neg (seqVarLit_valid hbase hk (by omega) (by omega))
            · exact seqVarLit_valid hbase hk hmid.2 (by omega)
        · simp at h2
      · split at h3
        · rename_i hi0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          subst h3
          exact valid_pair_aux (validLit_neg hlv)
            (validLit_neg (seqVarLit_valid hbase hk (by omega) (by omega)))
        · simp at h3

def atLeastSeqStep (base k i : Nat) (l : Lit) : CNF :=
  if i == 0 then
    [[-seqVarLit base k 0 0, l]] ++
    ((List.range (k - 1)).map fun j => [-seqVarLit base k 0 (j + 1)])
  else
    [[-seqVarLit base k i 0, seqVarLit base k (i - 1) 0, l]] ++
    ((List.range (k - 1)).flatMap fun j =>
      [ [-seqVarLit base k i (j + 1), seqVarLit base k (i - 1) j],
        [-seqVarLit base k i (j + 1), seqVarLit base k (i - 1) (j + 1), l] ])

def atLeastSeq (lits : List Lit) (k base : Nat) : CNF × Nat :=
  if k == 0 then ([], base)
  else if lits.length < k then ([[]], base)
  else
    ((((List.range lits.length).zip lits).flatMap fun (i, l) => atLeastSeqStep base k i l) ++
      [[seqVarLit base k (lits.length - 1) (k - 1)]],
      base + lits.length * k)

theorem atLeastSeq_top_le (lits : List Lit) (k base : Nat) :
    base ≤ (atLeastSeq lits k base).2 := by
  unfold atLeastSeq
  split
  · exact Nat.le_refl base
  · split
    · exact Nat.le_refl base
    · exact Nat.le_add_right base _

theorem atLeastSeq_valid {lits : List Lit} {k base : Nat} (hbase : 0 < base)
    (hkm : k ≤ lits.length) (hlits : ∀ l ∈ lits, ValidLitLt base l) :
    ValidCNFLt (atLeastSeq lits k base).2 (atLeastSeq lits k base).1 := by
  unfold atLeastSeq
  split
  · intro c hc; simp at hc
  · rename_i hk0
    have hk : 0 < k := by
      cases k with
      | zero => simp at hk0
      | succ k' => exact Nat.succ_pos k'
    have hnot : ¬ (lits.length < k) := Nat.not_lt.mpr hkm
    simp only [hnot, ↓reduceIte]
    let m := lits.length
    let top := base + m * k
    have hbase_top : base ≤ top := Nat.le_add_right base _
    intro c hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨⟨i, l⟩, hil, hcstep⟩ | rfl
    · have hi : i < m := List.mem_range.mp (List.of_mem_zip hil).1
      have hl_mem : l ∈ lits := (List.of_mem_zip hil).2
      have hlv : ValidLitLt top l := by
        obtain ⟨hl0, hlt⟩ := hlits l hl_mem
        exact ⟨hl0, Nat.lt_of_lt_of_le hlt hbase_top⟩
      unfold atLeastSeqStep at hcstep
      split at hcstep
      · rename_i hi0
        have heq0 : i = 0 := by
          cases i with
          | zero => rfl
          | succ _ => simp at hi0
        subst heq0
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hcstep
        rcases hcstep with rfl | ⟨j, hj, rfl⟩
        · exact valid_pair_aux (validLit_neg (seqVarLit_valid_le hbase hk (by omega) hk)) hlv
        · exact ⟨by simp, fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            subst hx
            exact validLit_neg (seqVarLit_valid_le hbase hk (by omega) (by omega))⟩
      · rename_i hi0
        have hipos : 0 < i := by
          cases i with
          | zero => simp at hi0
          | succ _ => exact Nat.succ_pos _
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hcstep
        rcases hcstep with rfl | ⟨j, hj, hc2⟩
        · refine ⟨by simp, fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact validLit_neg (seqVarLit_valid_le hbase hk hi hk)
          · exact seqVarLit_valid_le hbase hk (by omega) hk
          · exact hlv
        · rcases hc2 with rfl | rfl
          · exact valid_pair_aux
              (validLit_neg (seqVarLit_valid_le hbase hk hi (by omega)))
              (seqVarLit_valid_le hbase hk (by omega) (by omega))
          · refine ⟨by simp, fun x hx => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact validLit_neg (seqVarLit_valid_le hbase hk hi (by omega))
            · exact seqVarLit_valid_le hbase hk (by omega) (by omega)
            · exact hlv
    · exact ⟨by simp, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact seqVarLit_valid_le hbase hk (by omega) (by omega)⟩

def lexGeBool (a : Nat → Bool) : List Lit → List Lit → Bool
  | [], _ => true
  | _ :: _, [] => true
  | x :: xs, y :: ys =>
    let vx := evalLit a x
    let vy := evalLit a y
    if vx == vy then lexGeBool a xs ys else vx

def lexVarLit (base k : Nat) : Lit := Int.ofNat (base + k)

private theorem lexVarLit_valid {base m k : Nat} (hbase : 0 < base) (hk : k + 1 < m) :
    ValidLitLt (base + (m - 1)) (lexVarLit base k) :=
  validLitLt_ofNat (by omega) (by omega)

def lexGeEncStep (base m k : Nat) (x y : Lit) : CNF :=
  let c1 := if k == 0 then [[x, -y]] else [[-lexVarLit base (k - 1), x, -y]]
  let c2 :=
    if k + 1 < m then
      if k == 0 then
        [[lexVarLit base 0, -x, -y], [lexVarLit base 0, x, y]]
      else
        [ [lexVarLit base k, -lexVarLit base (k - 1), -x, -y],
          [lexVarLit base k, -lexVarLit base (k - 1), x, y] ]
    else []
  c1 ++ c2

def lexGeEnc (xs ys : List Lit) (base : Nat) : CNF × Nat :=
  if xs.length == 0 then ([], base)
  else
    (((List.range xs.length).zip (xs.zip ys)).flatMap fun (k, (x, y)) =>
        lexGeEncStep base xs.length k x y,
      base + (xs.length - 1))

theorem lexGeEnc_top_le (xs ys : List Lit) (base : Nat) :
    base ≤ (lexGeEnc xs ys base).2 := by
  unfold lexGeEnc
  split
  · exact Nat.le_refl base
  · exact Nat.le_add_right base _

theorem lexGeEnc_valid {xs ys : List Lit} {base : Nat} (hbase : 0 < base)
    (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLitLt base l) (hys : ∀ l ∈ ys, ValidLitLt base l) :
    ValidCNFLt (lexGeEnc xs ys base).2 (lexGeEnc xs ys base).1 := by
  unfold lexGeEnc
  split
  · intro c hc; simp at hc
  · rename_i hm0
    let m := xs.length
    let top := base + (m - 1)
    have hbase_top : base ≤ top := Nat.le_add_right base _
    intro c hc
    simp only [List.mem_flatMap] at hc
    obtain ⟨⟨k, ⟨x, y⟩⟩, hmem, hcstep⟩ := hc
    have hk : k < m := List.mem_range.mp (List.of_mem_zip hmem).1
    have hxy : (x, y) ∈ xs.zip ys := (List.of_mem_zip hmem).2
    have hx_mem : x ∈ xs := (List.of_mem_zip hxy).1
    have hy_mem : y ∈ ys := (List.of_mem_zip hxy).2
    have hxv : ValidLitLt top x := by
      obtain ⟨h0, hlt⟩ := hxs x hx_mem
      exact ⟨h0, Nat.lt_of_lt_of_le hlt hbase_top⟩
    have hyv : ValidLitLt top y := by
      obtain ⟨h0, hlt⟩ := hys y hy_mem
      exact ⟨h0, Nat.lt_of_lt_of_le hlt hbase_top⟩
    unfold lexGeEncStep at hcstep
    simp only [List.mem_append] at hcstep
    cases hcstep with
    | inl hc1 =>
      split at hc1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
        subst hc1
        exact valid_pair_aux hxv (validLit_neg hyv)
      · rename_i hk0
        have hkpos : 0 < k := by
          cases k with
          | zero => simp at hk0
          | succ _ => exact Nat.succ_pos _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
        subst hc1
        refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact validLit_neg (lexVarLit_valid hbase (by omega))
        · exact hxv
        · exact validLit_neg hyv
    | inr hc2 =>
      split at hc2
      · rename_i hkm
        split at hc2
        · rename_i hk0
          have heq0 : k = 0 := by
            cases k with
            | zero => rfl
            | succ _ => simp at hk0
          subst heq0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl
          · refine ⟨by simp, fun l hl => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact lexVarLit_valid hbase hkm
            · exact validLit_neg hxv
            · exact validLit_neg hyv
          · refine ⟨by simp, fun l hl => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact lexVarLit_valid hbase hkm
            · exact hxv
            · exact hyv
        · rename_i hk0
          have hkpos : 0 < k := by
            cases k with
            | zero => simp at hk0
            | succ _ => exact Nat.succ_pos _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl
          · refine ⟨by simp, fun l hl => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact lexVarLit_valid hbase hkm
            · exact validLit_neg (lexVarLit_valid hbase (by omega))
            · exact validLit_neg hxv
            · exact validLit_neg hyv
          · refine ⟨by simp, fun l hl => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · exact lexVarLit_valid hbase hkm
            · exact validLit_neg (lexVarLit_valid hbase (by omega))
            · exact hxv
            · exact hyv
      · simp at hc2

def chainBlocks {α : Type} (xs : List α) (f : α → Nat → CNF × Nat) (top : Nat) : CNF × Nat :=
  match xs with
  | [] => ([], top)
  | x :: rest =>
    let r1 := f x top
    let r2 := chainBlocks rest f r1.2
    (r1.1 ++ r2.1, r2.2)

theorem chainBlocks_top_le {α : Type} (xs : List α) (f : α → Nat → CNF × Nat)
    (hf : ∀ x top, top ≤ (f x top).2) (top : Nat) :
    top ≤ (chainBlocks xs f top).2 := by
  induction xs generalizing top with
  | nil => exact Nat.le_refl top
  | cons x rest ih =>
    unfold chainBlocks
    exact Nat.le_trans (hf x top) (ih (f x top).2)

theorem chainBlocks_valid {α : Type} (xs : List α) (f : α → Nat → CNF × Nat)
    (htop_le : ∀ x top, top ≤ (f x top).2)
    (hvalid : ∀ x ∈ xs, ∀ top, top0 ≤ top → ValidCNFLt (f x top).2 (f x top).1)
    {top : Nat} (ht : top0 ≤ top) :
    ValidCNFLt (chainBlocks xs f top).2 (chainBlocks xs f top).1 := by
  induction xs generalizing top with
  | nil =>
    intro c hc
    simp [chainBlocks] at hc
  | cons x rest ih =>
    unfold chainBlocks
    have h1 : ValidCNFLt (f x top).2 (f x top).1 := hvalid x List.mem_cons_self top ht
    have h12 : (f x top).2 ≤ (chainBlocks rest f (f x top).2).2 :=
      chainBlocks_top_le rest f htop_le (f x top).2
    have h2 : ValidCNFLt (chainBlocks rest f (f x top).2).2
        (chainBlocks rest f (f x top).2).1 :=
      ih (fun y hy => hvalid y (List.mem_cons_of_mem _ hy))
        (Nat.le_trans ht (htop_le x top))
    exact ValidCNFLt.append (ValidCNFLt.mono h12 h1) h2

def degLits (n r0 u : Nat) : List Lit :=
  ((List.range n).filter fun v =>
    v != u && !((u < 2 && r0 ≤ v) || (v < 2 && r0 ≤ u))).map fun v => eLit n u v

theorem degLits_valid {n r0 u top : Nat} (hu : u < n) (htop : baseTop n ≤ top) :
    ∀ l ∈ degLits n r0 u, ValidLitLt top l := by
  intro l hl
  simp only [degLits, List.mem_map, List.mem_filter, List.mem_range] at hl
  obtain ⟨v, ⟨hv, _⟩, rfl⟩ := hl
  exact eLit_valid n u v top hu hv htop

def cnfGen (n r0 D T : Nat) : CNF × Nat :=
  let c0 := coreClauses n r0
  let b1 := chainBlocks (List.range n) (fun u top => atMostSeq (degLits n r0 u) D top) (baseTop n)
  let b2 := atLeastSeq ((cpairs n r0).map fun (u, v) => cLit n u v) T b1.2
  let b3 := chainBlocks (List.range (n - r0 - 1))
    (fun o top =>
      lexGeEnc
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o))
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o + 1))
        top)
    b2.2
  (c0 ++ b1.1 ++ b2.1 ++ b3.1, b3.2)

theorem cnfGen_top_ge (n r0 D T : Nat) : baseTop n ≤ (cnfGen n r0 D T).2 := by
  unfold cnfGen
  dsimp only
  have h1 := chainBlocks_top_le (List.range n)
    (fun u top => atMostSeq (degLits n r0 u) D top)
    (fun u top => atMostSeq_top_le _ _ _) (baseTop n)
  have h2 := atLeastSeq_top_le ((cpairs n r0).map fun (u, v) => cLit n u v) T
    (chainBlocks (List.range n) (fun u top => atMostSeq (degLits n r0 u) D top) (baseTop n)).2
  have h3 := chainBlocks_top_le (List.range (n - r0 - 1))
    (fun o top =>
      lexGeEnc
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o))
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o + 1))
        top)
    (fun o top => lexGeEnc_top_le _ _ _)
    (atLeastSeq ((cpairs n r0).map fun (u, v) => cLit n u v) T
      (chainBlocks (List.range n) (fun u top => atMostSeq (degLits n r0 u) D top) (baseTop n)).2).2
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem cnfGen_valid {n r0 D T : Nat} (hr0 : 3 ≤ r0) (hle : r0 ≤ n)
    (hT : T ≤ (cpairs n r0).length) :
    ValidCNFLt (cnfGen n r0 D T).2 (cnfGen n r0 D T).1 := by
  unfold cnfGen
  dsimp only
  have hb : 0 < baseTop n := by unfold baseTop; omega
  let b1 := chainBlocks (List.range n) (fun u top => atMostSeq (degLits n r0 u) D top) (baseTop n)
  let b2 := atLeastSeq ((cpairs n r0).map fun (u, v) => cLit n u v) T b1.2
  let b3 := chainBlocks (List.range (n - r0 - 1))
    (fun o top =>
      lexGeEnc
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o))
        ((List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o + 1))
        top)
    b2.2
  have htop1 : baseTop n ≤ b1.2 := chainBlocks_top_le _ _ (fun _ _ => atMostSeq_top_le _ _ _) _
  have htop2 : b1.2 ≤ b2.2 := atLeastSeq_top_le _ _ _
  have htop3 : b2.2 ≤ b3.2 := chainBlocks_top_le _ _ (fun _ _ => lexGeEnc_top_le _ _ _) _
  have h0 : ValidCNFLt (baseTop n) (coreClauses n r0) :=
    coreClauses_valid hr0 hle (Nat.le_refl _)
  have h1 : ValidCNFLt b1.2 b1.1 :=
    chainBlocks_valid (List.range n) _ (fun _ _ => atMostSeq_top_le _ _ _)
      (fun u hu top ht => atMostSeq_valid (by omega)
        (degLits_valid (List.mem_range.mp hu) ht))
      (Nat.le_refl _)
  have h2 : ValidCNFLt b2.2 b2.1 := by
    apply atLeastSeq_valid (by omega)
    · simpa [List.length_map] using hT
    · intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨⟨u, v⟩, hcp, rfl⟩ := hl
      obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
      exact cLit_valid n u v b1.2 (by omega) hv htop1
  have h3 : ValidCNFLt b3.2 b3.1 :=
    chainBlocks_valid (List.range (n - r0 - 1)) _ (fun _ _ => lexGeEnc_top_le _ _ _)
      (fun o ho top ht => by
        have ho_lt : o < n - r0 - 1 := List.mem_range.mp ho
        apply lexGeEnc_valid (by omega)
        · simp [List.length_map]
        · intro l hl
          simp only [List.mem_map, List.mem_range] at hl
          obtain ⟨s, hs, rfl⟩ := hl
          exact eLit_valid n (2 + s) (r0 + o) top (by omega) (by omega) ht
        · intro l hl
          simp only [List.mem_map, List.mem_range] at hl
          obtain ⟨s, hs, rfl⟩ := hl
          exact eLit_valid n (2 + s) (r0 + o + 1) top (by omega) (by omega) ht)
      (Nat.le_trans htop1 htop2)
  exact ValidCNFLt.append
    (ValidCNFLt.append
      (ValidCNFLt.append
        (ValidCNFLt.mono (Nat.le_trans htop1 (Nat.le_trans htop2 htop3)) h0)
        (ValidCNFLt.mono (Nat.le_trans htop2 htop3) h1))
      (ValidCNFLt.mono htop3 h2))
    h3

def validC6Tuple (n : Nat) (t : C6Tuple) : Bool :=
  let (v0, v1, v2, v3, v4, v5) := t
  v0 < n && v1 < n && v2 < n && v3 < n && v4 < n && v5 < n &&
  v0 != v1 && v0 != v2 && v0 != v3 && v0 != v4 && v0 != v5 &&
  v1 != v2 && v1 != v3 && v1 != v4 && v1 != v5 &&
  v2 != v3 && v2 != v4 && v2 != v5 &&
  v3 != v4 && v3 != v5 &&
  v4 != v5

def c6CutClause (n : Nat) (t : C6Tuple) : Clause :=
  let (v0, v1, v2, v3, v4, v5) := t
  [ -eLit n v0 v1, -eLit n v1 v2, -eLit n v2 v3,
    -eLit n v3 v4, -eLit n v4 v5, -eLit n v5 v0 ]

def c6CutClauses (n : Nat) (ts : List C6Tuple) : CNF :=
  ts.map (c6CutClause n)

theorem c6CutClauses_valid {n top : Nat} {ts : List C6Tuple}
    (hts : ∀ t ∈ ts, validC6Tuple n t = true) (htop : baseTop n ≤ top) :
    ValidCNFLt top (c6CutClauses n ts) := by
  intro c hc
  simp only [c6CutClauses, List.mem_map] at hc
  obtain ⟨⟨v0, v1, v2, v3, v4, v5⟩, ht, rfl⟩ := hc
  have hv := hts _ ht
  simp only [validC6Tuple, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by unfold c6CutClause; simp, fun l hl => ?_⟩
  simp only [c6CutClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact neg_eLit_valid n v0 v1 top hv0 hv1 htop
  · exact neg_eLit_valid n v1 v2 top hv1 hv2 htop
  · exact neg_eLit_valid n v2 v3 top hv2 hv3 htop
  · exact neg_eLit_valid n v3 v4 top hv3 hv4 htop
  · exact neg_eLit_valid n v4 v5 top hv4 hv5 htop
  · exact neg_eLit_valid n v5 v0 top hv5 hv0 htop

def profileUnitClausesD6 (n k11 k10 k01 : Nat) : CNF :=
  ((List.range k11).flatMap fun i => [[eLit n 0 (2 + i)], [eLit n 1 (2 + i)]]) ++
  ((List.range k10).flatMap fun i => [[eLit n 0 (2 + k11 + i)], [-eLit n 1 (2 + k11 + i)]]) ++
  ((List.range k01).flatMap fun i => [[-eLit n 0 (2 + k11 + k10 + i)], [eLit n 1 (2 + k11 + k10 + i)]])

theorem profileUnitClausesD6_valid {n k11 k10 k01 top : Nat}
    (hsum : 2 + k11 + k10 + k01 ≤ n) (htop : baseTop n ≤ top) :
    ValidCNFLt top (profileUnitClausesD6 n k11 k10 k01) := by
  unfold profileUnitClausesD6
  refine ValidCNFLt.append (ValidCNFLt.append ?_ ?_) ?_
  · intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨i, hi, hc2⟩ := hc
    rcases hc2 with rfl | rfl
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact eLit_valid n 0 (2 + i) top (by omega) (by omega) htop⟩
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact eLit_valid n 1 (2 + i) top (by omega) (by omega) htop⟩
  · intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨i, hi, hc2⟩ := hc
    rcases hc2 with rfl | rfl
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact eLit_valid n 0 (2 + k11 + i) top (by omega) (by omega) htop⟩
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact neg_eLit_valid n 1 (2 + k11 + i) top (by omega) (by omega) htop⟩
  · intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨i, hi, hc2⟩ := hc
    rcases hc2 with rfl | rfl
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact neg_eLit_valid n 0 (2 + k11 + k10 + i) top (by omega) (by omega) htop⟩
    · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact eLit_valid n 1 (2 + k11 + k10 + i) top (by omega) (by omega) htop⟩

def commonNbrsD6 (n r0 u v : Nat) : List Nat :=
  (List.range n).filter fun w =>
    w != u && w != v && !((u < 2 && r0 ≤ w) || (v < 2 && r0 ≤ w))

def b1ZeroClausesD6 (n r0 : Nat) : CNF :=
  (cpairs n r0).flatMap fun (u, v) =>
    (commonNbrsD6 n r0 u v).map fun w =>
      [-cLit n u v, -eLit n u w, -eLit n v w]

theorem b1ZeroClausesD6_valid {n r0 top : Nat} (hle : r0 ≤ n) (htop : baseTop n ≤ top) :
    ValidCNFLt top (b1ZeroClausesD6 n r0) := by
  intro c hc
  simp only [b1ZeroClausesD6, List.mem_flatMap, List.mem_map, commonNbrsD6,
    List.mem_filter, List.mem_range] at hc
  obtain ⟨⟨u, v⟩, hcp, w, ⟨hw, _⟩, rfl⟩ := hc
  obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
  refine ⟨by simp, fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact neg_cLit_valid n u v top (by omega) hv htop
  · exact neg_eLit_valid n u w top (by omega) hw htop
  · exact neg_eLit_valid n v w top hv hw htop

def lightBaseCNF (n r0 D T k11 k10 k01 : Nat) : CNF × Nat :=
  let g := cnfGen n r0 D T
  let dMin := max 1 (r0 - D)
  let m := chainBlocks (List.range n) (fun u top => atLeastSeq (degLits n r0 u) dMin top) g.2
  (g.1 ++ profileUnitClausesD6 n k11 k10 k01 ++ m.1, m.2)

theorem lightBaseCNF_top_ge (n r0 D T k11 k10 k01 : Nat) :
    baseTop n ≤ (lightBaseCNF n r0 D T k11 k10 k01).2 := by
  unfold lightBaseCNF
  dsimp only
  have h1 := cnfGen_top_ge n r0 D T
  have h2 := chainBlocks_top_le (List.range n)
    (fun u top => atLeastSeq (degLits n r0 u) (max 1 (r0 - D)) top)
    (fun _ _ => atLeastSeq_top_le _ _ _) (cnfGen n r0 D T).2
  exact Nat.le_trans h1 h2

theorem lightBaseCNF_valid {n r0 D T k11 k10 k01 : Nat}
    (hr0 : 3 ≤ r0) (hle : r0 ≤ n) (hT : T ≤ (cpairs n r0).length)
    (hsum : 2 + k11 + k10 + k01 ≤ n)
    (hdeg : ∀ u < n, max 1 (r0 - D) ≤ (degLits n r0 u).length) :
    ValidCNFLt (lightBaseCNF n r0 D T k11 k10 k01).2
      (lightBaseCNF n r0 D T k11 k10 k01).1 := by
  unfold lightBaseCNF
  dsimp only
  let g := cnfGen n r0 D T
  let m := chainBlocks (List.range n)
    (fun u top => atLeastSeq (degLits n r0 u) (max 1 (r0 - D)) top) g.2
  have hg_ge : baseTop n ≤ g.2 := cnfGen_top_ge n r0 D T
  have hm_ge : g.2 ≤ m.2 :=
    chainBlocks_top_le _ _ (fun _ _ => atLeastSeq_top_le _ _ _) _
  have hb : 0 < baseTop n := by unfold baseTop; omega
  have hbase : ValidCNFLt g.2 g.1 := cnfGen_valid hr0 hle hT
  have hprof : ValidCNFLt g.2 (profileUnitClausesD6 n k11 k10 k01) :=
    profileUnitClausesD6_valid hsum hg_ge
  have hmin : ValidCNFLt m.2 m.1 :=
    chainBlocks_valid (List.range n) _ (fun _ _ => atLeastSeq_top_le _ _ _)
      (fun u hu top ht => by
        have hu_lt : u < n := List.mem_range.mp hu
        refine atLeastSeq_valid (by omega) ?_ (degLits_valid hu_lt ht)
        simpa [List.length_map] using hdeg u hu_lt)
      hg_ge
  exact ValidCNFLt.append
    (ValidCNFLt.append (ValidCNFLt.mono hm_ge hbase) (ValidCNFLt.mono hm_ge hprof))
    hmin

def s11BridgeClausesD6 (n r0 k11 k10 k01 : Nat) : CNF :=
  if k11 < 1 then []
  else
    let s11 := (List.range k11).map (2 + ·)
    let s10 := (List.range k10).map (2 + k11 + ·)
    let s01 := (List.range k01).map (2 + k11 + k10 + ·)
    let oVerts := (List.range (n - r0)).map (r0 + ·)
    oVerts.flatMap fun o =>
      (if 1 ≤ k11 then
        s10.flatMap fun a => s01.map fun b => [-eLit n o a, -eLit n o b]
       else []) ++
      (if 2 ≤ k11 then
        (s10.flatMap fun a => s11.map fun b => [-eLit n o a, -eLit n o b]) ++
        (s01.flatMap fun a => s11.map fun b => [-eLit n o a, -eLit n o b])
       else []) ++
      (if 3 ≤ k11 then
        (orderedPairs s11).map fun (a, b) => [-eLit n o a, -eLit n o b]
       else [])

theorem s11BridgeClausesD6_valid {n r0 k11 k10 k01 top : Nat}
    (hle : r0 ≤ n) (hsum : 2 + k11 + k10 + k01 ≤ n) (htop : baseTop n ≤ top) :
    ValidCNFLt top (s11BridgeClausesD6 n r0 k11 k10 k01) := by
  unfold s11BridgeClausesD6
  split
  · intro c hc; simp at hc
  · intro c hc
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨o, ⟨o', ho', rfl⟩, hc2⟩ := hc
    have ho : r0 + o' < n := by omega
    simp only [List.mem_append] at hc2
    rcases hc2 with (h1 | h2) | h3
    · split at h1
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h1
        obtain ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩ := h1
        exact valid_pair_aux
          (neg_eLit_valid n (r0 + o') (2 + k11 + i) top ho (by omega) htop)
          (neg_eLit_valid n (r0 + o') (2 + k11 + k10 + j) top ho (by omega) htop)
      · simp at h1
    · split at h2
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h2
        rcases h2 with ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩ |
            ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩
        · exact valid_pair_aux
            (neg_eLit_valid n (r0 + o') (2 + k11 + i) top ho (by omega) htop)
            (neg_eLit_valid n (r0 + o') (2 + j) top ho (by omega) htop)
        · exact valid_pair_aux
            (neg_eLit_valid n (r0 + o') (2 + k11 + k10 + i) top ho (by omega) htop)
            (neg_eLit_valid n (r0 + o') (2 + j) top ho (by omega) htop)
      · simp at h2
    · split at h3
      · simp only [List.mem_map] at h3
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := h3
        obtain ⟨ha, hb⟩ := mem_orderedPairs hab
        simp only [List.mem_map, List.mem_range] at ha hb
        obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨j, hj, rfl⟩ := hb
        exact valid_pair_aux
          (neg_eLit_valid n (r0 + o') (2 + i) top ho (by omega) htop)
          (neg_eLit_valid n (r0 + o') (2 + j) top ho (by omega) htop)
      · simp at h3

def r12LightBaseCNF (n D T : Nat) : CNF × Nat :=
  let r0 := 2 * D
  let lb := lightBaseCNF n r0 D T 0 (D - 1) (D - 1)
  (lb.1 ++ b1ZeroClausesD6 n r0, lb.2)

theorem r12LightBaseCNF_top_ge (n D T : Nat) :
    baseTop n ≤ (r12LightBaseCNF n D T).2 := by
  unfold r12LightBaseCNF
  dsimp only
  exact lightBaseCNF_top_ge n (2 * D) D T 0 (D - 1) (D - 1)

theorem r12LightBaseCNF_valid {n D T : Nat}
    (hD : 2 ≤ D) (hle : 2 * D ≤ n) (hT : T ≤ (cpairs n (2 * D)).length)
    (hdeg : ∀ u < n, max 1 (2 * D - D) ≤ (degLits n (2 * D) u).length) :
    ValidCNFLt (r12LightBaseCNF n D T).2 (r12LightBaseCNF n D T).1 := by
  unfold r12LightBaseCNF
  dsimp only
  have h1 := lightBaseCNF_valid (D := D) (T := T) (k11 := 0) (k10 := D - 1) (k01 := D - 1)
    (by omega) hle hT (by omega) hdeg
  have h2 := b1ZeroClausesD6_valid (n := n) (r0 := 2 * D) hle
    (lightBaseCNF_top_ge n (2 * D) D T 0 (D - 1) (D - 1))
  exact ValidCNFLt.append h1 h2

inductive LeafModeD6 where
  | unsplit
  | light (k11 k10 k01 : Nat) (useT2m : Bool)
  | r12Light
  deriving DecidableEq, Repr

structure LeafD6 where
  n : Nat
  r0 : Nat
  mode : LeafModeD6
  extraCuts : List C6Tuple := []
  deriving DecidableEq, Repr

def leafIdD6 (leaf : LeafD6) : String :=
  match leaf.mode with
  | .unsplit => s!"n{leaf.n}_r{leaf.r0}_unsplit_t1"
  | .light k11 k10 k01 useT2m =>
    let t2 := if useT2m then "t2m" else "not2m"
    s!"n{leaf.n}_r{leaf.r0}_p{k11}_{k10}_{k01}_{t2}"
  | .r12Light => s!"n{leaf.n}_r{leaf.r0}_r12light"

def unsplitAnchorT1TuplesD6 (n r0 : Nat) : List C6Tuple :=
  let sVerts := (List.range (r0 - 2)).map (2 + ·)
  let soVerts := (List.range (n - 2)).map (2 + ·)
  sVerts.flatMap fun a =>
    sVerts.flatMap fun b =>
      if a == b then []
      else
        soVerts.flatMap fun u =>
          if u == a || u == b then []
          else
            soVerts.filterMap fun v =>
              if v == a || v == b || v == u then none
              else some (0, a, u, v, b, 1)

def profAnchorC6TuplesD6 (n r0 k11 k10 k01 : Nat) (useT2m : Bool) : List C6Tuple :=
  let s11 := (List.range k11).map (2 + ·)
  let s10 := (List.range k10).map (2 + k11 + ·)
  let s01 := (List.range k01).map (2 + k11 + k10 + ·)
  let n0 := s11 ++ s10
  let n1 := s11 ++ s01
  let sVerts := (List.range (r0 - 2)).map (2 + ·)
  let oVerts := (List.range (n - r0)).map (r0 + ·)
  let soVerts := (List.range (n - 2)).map (2 + ·)
  let t1 :=
    n0.flatMap fun a0 =>
      n1.flatMap fun a1 =>
        if a0 == a1 then []
        else
          soVerts.flatMap fun u =>
            if u == a0 || u == a1 then []
            else
              soVerts.filterMap fun v =>
                if v == a0 || v == a1 || v == u then none
                else some (0, a0, u, v, a1, 1)
  let t2b :=
    [(0, n0), (1, n1)].flatMap fun (z, nz) =>
      (orderedPairs nz).flatMap fun (a, b) =>
        let rem := sVerts.filter fun s => s != a && s != b
        rem.flatMap fun s1 =>
          rem.flatMap fun s2 =>
            if s2 == s1 then []
            else
              rem.filterMap fun s3 =>
                if s3 == s1 || s3 == s2 then none
                else some (z, a, s1, s2, s3, b)
  let t2m :=
    if !useT2m then []
    else
      [(0, n0), (1, n1)].flatMap fun (z, nz) =>
        (orderedPairs nz).flatMap fun (a, b) =>
          let rem := sVerts.filter fun s => s != a && s != b
          oVerts.flatMap fun o1 =>
            oVerts.flatMap fun o2 =>
              if o2 == o1 then []
              else
                rem.map fun c => (z, a, o1, c, o2, b)
  t1 ++ t2b ++ t2m

def anchorC6TuplesD6 (leaf : LeafD6) : List C6Tuple :=
  match leaf.mode with
  | .unsplit => unsplitAnchorT1TuplesD6 leaf.n leaf.r0
  | .light k11 k10 k01 useT2m => profAnchorC6TuplesD6 leaf.n leaf.r0 k11 k10 k01 useT2m
  | .r12Light => profAnchorC6TuplesD6 leaf.n 12 0 5 5 false

def cnfD6Base (D T : Nat) (leaf : LeafD6) : CNF × Nat :=
  match leaf.mode with
  | .unsplit => cnfGen leaf.n leaf.r0 D T
  | .light k11 k10 k01 _ =>
    let lb := lightBaseCNF leaf.n leaf.r0 D T k11 k10 k01
    (lb.1 ++ s11BridgeClausesD6 leaf.n leaf.r0 k11 k10 k01, lb.2)
  | .r12Light => r12LightBaseCNF leaf.n D T

def cnfD6Gen (D T : Nat) (leaf : LeafD6) : CNF × Nat :=
  let b := cnfD6Base D T leaf
  let allCuts := (anchorC6TuplesD6 leaf ++ leaf.extraCuts).filter (validC6Tuple leaf.n)
  (b.1 ++ c6CutClauses leaf.n allCuts, b.2 - 1)

def cnfD6 (leaf : LeafD6) : CNF :=
  (cnfD6Gen 6 21 leaf).1

def cnfD6NumVars (leaf : LeafD6) : Nat :=
  (cnfD6Gen 6 21 leaf).2

def ValidLeafParamsD6 (D T : Nat) (leaf : LeafD6) : Prop :=
  3 ≤ leaf.r0 ∧ leaf.r0 ≤ leaf.n ∧ T ≤ (cpairs leaf.n leaf.r0).length ∧
  match leaf.mode with
  | .unsplit => True
  | .light k11 k10 k01 _ =>
    2 + k11 + k10 + k01 ≤ leaf.n ∧
    ∀ u < leaf.n, max 1 (leaf.r0 - D) ≤ (degLits leaf.n leaf.r0 u).length
  | .r12Light =>
    2 ≤ D ∧ leaf.r0 = 2 * D ∧
    ∀ u < leaf.n, max 1 (2 * D - D) ≤ (degLits leaf.n (2 * D) u).length

theorem cnfD6Base_top_ge {D T : Nat} (leaf : LeafD6) :
    baseTop leaf.n ≤ (cnfD6Base D T leaf).2 := by
  rcases leaf with ⟨n, r0, mode, extra⟩
  cases mode with
  | unsplit => exact cnfGen_top_ge n r0 D T
  | light k11 k10 k01 useT2m => exact lightBaseCNF_top_ge n r0 D T k11 k10 k01
  | r12Light => exact r12LightBaseCNF_top_ge n D T

theorem cnfD6Base_valid {D T : Nat} {leaf : LeafD6}
    (hp : ValidLeafParamsD6 D T leaf) :
    ValidCNFLt (cnfD6Base D T leaf).2 (cnfD6Base D T leaf).1 := by
  rcases leaf with ⟨n, r0, mode, extra⟩
  rcases hp with ⟨hr0, hle, hT, hmode⟩
  cases mode with
  | unsplit =>
    dsimp only [cnfD6Base]
    exact cnfGen_valid hr0 hle hT
  | light k11 k10 k01 useT2m =>
    rcases hmode with ⟨hsum, hdeg⟩
    dsimp only [cnfD6Base]
    exact ValidCNFLt.append
      (lightBaseCNF_valid hr0 hle hT hsum hdeg)
      (s11BridgeClausesD6_valid hle hsum (lightBaseCNF_top_ge n r0 D T k11 k10 k01))
  | r12Light =>
    rcases hmode with ⟨hD, hr0_eq, hdeg⟩
    dsimp only [cnfD6Base]
    rw [hr0_eq] at hle hT
    exact r12LightBaseCNF_valid hD hle hT hdeg

theorem cnfD6Gen_valid {D T : Nat} {leaf : LeafD6}
    (hp : ValidLeafParamsD6 D T leaf) :
    ValidCNF (cnfD6Gen D T leaf).2 (cnfD6Gen D T leaf).1 := by
  unfold cnfD6Gen
  dsimp only
  have hge : baseTop leaf.n ≤ (cnfD6Base D T leaf).2 := cnfD6Base_top_ge leaf
  have htop : 0 < (cnfD6Base D T leaf).2 := by
    have := baseTop_eq leaf.n
    omega
  apply ValidCNFLt.toValidCNF htop
  exact ValidCNFLt.append
    (cnfD6Base_valid hp)
    (c6CutClauses_valid (fun t ht => (List.mem_filter.mp ht).2) hge)

theorem cnfD6_valid {leaf : LeafD6} (hp : ValidLeafParamsD6 6 21 leaf) :
    ValidCNF (cnfD6NumVars leaf) (cnfD6 leaf) :=
  cnfD6Gen_valid hp

def leafKeyD6 (leaf : LeafD6) : List Nat :=
  match leaf.mode with
  | .unsplit => [leaf.n, leaf.r0, 0, 0, 0, 0, 0]
  | .light k11 k10 k01 useT2m => [leaf.n, leaf.r0, 1, k11, k10, k01, if useT2m then 1 else 0]
  | .r12Light => [leaf.n, leaf.r0, 2, 0, 0, 0, 0]

def strictlySortedBy {α : Type} (lt : α → α → Prop) [DecidableRel lt] : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (lt x y) && strictlySortedBy lt (y :: xs)

theorem strictlySortedBy_head_lt {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {x : α} {xs : List α} (h : strictlySortedBy lt (x :: xs) = true) :
    ∀ y ∈ xs, lt x y := by
  induction xs generalizing x with
  | nil => simp
  | cons z rest ih =>
    simp only [strictlySortedBy, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hrest
    · exact h.1
    · exact htrans x z y h.1 (ih h.2 y hrest)

theorem strictlySortedBy_nodup {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {xs : List α} (h : strictlySortedBy lt xs = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have hlt := strictlySortedBy_head_lt htrans h x hmem
      exact hirr x hlt
    · cases rest with
      | nil => simp
      | cons y ys =>
        simp only [strictlySortedBy, Bool.and_eq_true] at h
        exact ih h.2

end

end D6
