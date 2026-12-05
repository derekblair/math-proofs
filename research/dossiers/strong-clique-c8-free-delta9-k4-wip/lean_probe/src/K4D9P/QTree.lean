module

public import K4D9P.Bits

/-!
K4D9P.QTree — Q-list completeness certificate checker (PROOF §U; bridge item B4, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.QTree for phase B1; native, Neon review
pending). Core Lean only, no graphs.
A 7-vertex labelled graph is a 21-bit mask qm over the pair list `prs` (bit p ↔ pair prs[p]). `chkQ E cores survs t k inc`
checks an include/exclude tree `t` below the partial assignment `inc` of bits < k. Leaves: `cnt` (no completion has E
edges), `deg i j` (no completion has degM nonincreasing: maxdeg i < curdeg j), `core c` (the included edges contain
cores[c]), `surv` (complete, and inc is listed). `qt_sound`: every qm with E edges and nonincreasing degrees that
matches inc below k contains a listed core or is a listed survivor.
-/

@[expose] public section
namespace K4D9P
open K4D9C

/-- the 21 pairs of {0..6}, branching order (b from 6 down, a from b−1 down) -/
def prs : List (Nat × Nat) :=
  [(5, 6), (4, 6), (3, 6), (2, 6), (1, 6), (0, 6), (4, 5), (3, 5), (2, 5), (1, 5), (0, 5), (3, 4), (2, 4), (1, 4), (0, 4),
   (2, 3), (1, 3), (0, 3), (1, 2), (0, 2), (0, 1)]

def incid (p i : Nat) : Bool := (prs.getD p (0, 0)).1 == i || (prs.getD p (0, 0)).2 == i

def cntR (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntR f n + (if f n then 1 else 0)

def degM (qm i : Nat) : Nat := cntR (fun p => mem qm p && incid p i) 21

def sortedM (qm : Nat) : Prop := ∀ i j, i < j → j < 7 → degM qm j ≤ degM qm i

inductive QT where
  | node : QT → QT → QT
  | cnt : QT
  | deg : Nat → Nat → QT
  | core : Nat → QT
  | surv : QT

def chkQ (E : Nat) (cores survs : List Nat) : QT → Nat → Nat → Bool
  | .node t0 t1, k, inc => decide (k < 21) && chkQ E cores survs t0 (k + 1) inc &&
      chkQ E cores survs t1 (k + 1) (inc ||| 2 ^ k)
  | .cnt, k, inc => decide (popc k inc + (21 - k) < E) || decide (E < popc k inc)
  | .deg i j, k, inc => decide (i < j) && decide (j < 7) &&
      decide (cntR (fun p => mem inc p && incid p i) k + cntR (fun p => decide (k ≤ p) && incid p i) 21 <
        cntR (fun p => mem inc p && incid p j) k)
  | .core c, _, inc => decide (c < cores.length) && ((cores.getD c 0 &&& inc) == cores.getD c 0)
  | .surv, k, inc => decide (k = 21) && survs.contains inc

def GoodQ (cores survs : List Nat) (qm : Nat) : Prop :=
  (∃ c < cores.length, (cores.getD c 0 &&& qm) = cores.getD c 0) ∨ qm ∈ survs

theorem cntR_congr (f g : Nat → Bool) : ∀ n, (∀ p < n, f p = g p) → cntR f n = cntR g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cntR]
    rw [cntR_congr f g n (fun p hp => h p (by omega)), h n (by omega)]

theorem cntR_mono_f (f g : Nat → Bool) (hfg : ∀ p, f p = true → g p = true) : ∀ n, cntR f n ≤ cntR g n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [cntR]
    have := cntR_mono_f f g hfg n
    cases hf : f n
    · simp; omega
    · simp [hfg n hf]; omega

theorem cntR_mono_n (f : Nat → Bool) (k : Nat) : ∀ d, cntR f k ≤ cntR f (k + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have := cntR_mono_n f k d
    show cntR f k ≤ cntR f (k + d) + _
    omega

theorem cntR_split (f : Nat → Bool) (k : Nat) : ∀ n, k ≤ n →
    cntR f n ≤ cntR f k + cntR (fun p => decide (k ≤ p) && f p) n := by
  intro n hn
  induction n with
  | zero => simp [cntR]
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h | h
    · have : k = n + 1 := by omega
      subst this; omega
    · have := ih h
      simp only [cntR, decide_eq_true h, Bool.true_and]
      omega

theorem cntR_le (f : Nat → Bool) : ∀ n, cntR f n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [cntR]
    have := cntR_le f n
    split <;> omega

theorem popc_cntR (S : Nat) : ∀ n, popc n S = cntR (fun p => mem S p) n
  | 0 => rfl
  | n + 1 => by simp only [popc, cntR, popc_cntR S n]

theorem cntR_tail (f : Nat → Bool) (k : Nat) : ∀ n, cntR (fun p => decide (k ≤ p) && f p) n ≤ n - k := by
  intro n
  induction n with
  | zero => simp [cntR]
  | succ n ih =>
    simp only [cntR]
    by_cases h : k ≤ n
    · simp only [decide_eq_true h, Bool.true_and]; split <;> omega
    · simp only [decide_eq_false h, Bool.false_and]; simp; omega

theorem mem_two_pow (k p : Nat) : mem (2 ^ k) p = decide (p = k) := by
  rw [mem_iff_testBit, Nat.testBit_two_pow]
  by_cases h : p = k
  · subst h; simp
  · have h' : ¬ k = p := fun e => h e.symm
    simp [h, h']

theorem mem_ge {inc k p : Nat} (hinc : inc < 2 ^ k) (hp : k ≤ p) : mem inc p = false := by
  rw [mem_iff_testBit]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hinc (Nat.pow_le_pow_right (by omega) hp))

theorem cntR_stable (f : Nat → Bool) (n : Nat) (hf : ∀ p, n ≤ p → f p = false) : ∀ d, cntR f (n + d) = cntR f n
  | 0 => rfl
  | d + 1 => by
    show cntR f (n + d) + _ = _
    rw [cntR_stable f n hf d]
    have : f (n.add d) = false := hf (n + d) (by omega)
    rw [this]; simp

theorem cntR_hi {qm : Nat} (hqm : qm < 2 ^ 21) (g : Nat → Bool) (k : Nat) (hk : 21 ≤ k) :
    cntR (fun p => mem qm p && g p) k = cntR (fun p => mem qm p && g p) 21 := by
  have := cntR_stable (fun p => mem qm p && g p) 21 (fun p hp => by simp [mem_ge hqm hp]) (k - 21)
  rwa [show 21 + (k - 21) = k by omega] at this

theorem qt_sound (E : Nat) (cores survs : List Nat) : ∀ (t : QT) (k inc : Nat), inc < 2 ^ k →
    chkQ E cores survs t k inc = true → ∀ qm, qm < 2 ^ 21 → (∀ p < k, mem qm p = mem inc p) →
    popc 21 qm = E → sortedM qm → GoodQ cores survs qm := by
  intro t
  induction t with
  | node t0 t1 ih0 ih1 =>
    intro k inc hinc h qm hqm hmat hE hs
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, h0⟩, h1⟩ := h
    cases hb : mem qm k
    · refine ih0 (k + 1) inc (Nat.lt_of_lt_of_le hinc (Nat.pow_le_pow_right (by omega) (by omega))) h0 qm hqm ?_ hE hs
      intro p hp
      rcases Nat.lt_or_ge p k with h | h
      · exact hmat p h
      · have : p = k := by omega
        subst this; rw [hb, mem_ge hinc (Nat.le_refl _)]
    · refine ih1 (k + 1) (inc ||| 2 ^ k) (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hinc
        (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_lt_pow_right (by omega) (by omega))) h1 qm hqm ?_ hE hs
      intro p hp
      rw [mem_or, mem_two_pow]
      rcases Nat.lt_or_ge p k with h | h
      · rw [hmat p h]; simp [Nat.ne_of_lt h]
      · have : p = k := by omega
        subst this; simp [hb]
  | cnt =>
    intro k inc hinc h qm hqm hmat hE hs
    exfalso
    simp only [chkQ, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [popc_cntR] at h hE
    have hk : k ≤ 21 ∨ 21 < k := Nat.lt_or_ge 21 k |>.symm.imp id id
    rcases hk with hk | hk
    · have hc : cntR (fun p => mem qm p) k = cntR (fun p => mem inc p) k := cntR_congr _ _ k hmat
      have h1 := cntR_split (fun p => mem qm p) k 21 hk
      have h2 := cntR_tail (fun p => mem qm p) k 21
      have h3 := cntR_mono_n (fun p => mem qm p) k (21 - k)
      rw [show k + (21 - k) = 21 by omega] at h3
      omega
    · have hc : cntR (fun p => mem qm p) k = cntR (fun p => mem inc p) k := cntR_congr _ _ k hmat
      have h3 := cntR_hi hqm (fun _ => true) k (by omega)
      simp only [Bool.and_true] at h3
      omega
  | deg i j =>
    intro k inc hinc h qm hqm hmat hE hs
    exfalso
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hij, hj⟩, hlt⟩ := h
    have hsij := hs i j hij hj
    unfold degM at hsij
    rcases Nat.lt_or_ge 21 k with hk | hk
    · have hcj : cntR (fun p => mem inc p && incid p j) k = cntR (fun p => mem qm p && incid p j) k :=
        (cntR_congr _ _ k fun p hp => by rw [hmat p hp]).symm
      have hci : cntR (fun p => mem inc p && incid p i) k = cntR (fun p => mem qm p && incid p i) k :=
        (cntR_congr _ _ k fun p hp => by rw [hmat p hp]).symm
      have e1 := cntR_hi hqm (incid · i) k (by omega)
      have e2 := cntR_hi hqm (incid · j) k (by omega)
      omega
    · have hcj : cntR (fun p => mem inc p && incid p j) k = cntR (fun p => mem qm p && incid p j) k :=
        (cntR_congr _ _ k fun p hp => by rw [hmat p hp]).symm
      have hci : cntR (fun p => mem inc p && incid p i) k = cntR (fun p => mem qm p && incid p i) k :=
        (cntR_congr _ _ k fun p hp => by rw [hmat p hp]).symm
      have h1 := cntR_split (fun p => mem qm p && incid p i) k 21 hk
      have h2 := cntR_mono_f (fun p => decide (k ≤ p) && (mem qm p && incid p i))
        (fun p => decide (k ≤ p) && incid p i) (by
          intro p hp; simp only [Bool.and_eq_true] at hp ⊢; exact ⟨hp.1, hp.2.2⟩) 21
      have h3 := cntR_mono_n (fun p => mem qm p && incid p j) k (21 - k)
      rw [show k + (21 - k) = 21 by omega] at h3
      omega
  | core c =>
    intro k inc hinc h qm hqm hmat hE hs
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hc, hsub⟩ := h
    left
    refine ⟨c, hc, Nat.eq_of_testBit_eq fun p => ?_⟩
    rw [Nat.testBit_and]
    have hp := congrArg (fun x => x.testBit p) hsub
    simp only [Nat.testBit_and] at hp
    cases hcp : (cores.getD c 0).testBit p
    · simp
    · rw [hcp, Bool.true_and] at hp
      simp only [Bool.true_and]
      have hip : mem inc p = true := by rw [mem_iff_testBit]; exact hp
      have hpk : p < k := by
        rcases Nat.lt_or_ge p k with h | h
        · exact h
        · rw [mem_ge hinc h] at hip; exact absurd hip (by simp)
      rw [← mem_iff_testBit, hmat p hpk, hip]
  | surv =>
    intro k inc hinc h qm hqm hmat hE hs
    simp only [chkQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, hm⟩ := h
    subst hk
    right
    have : qm = inc := Nat.eq_of_testBit_eq fun p => by
      rcases Nat.lt_or_ge p 21 with h | h
      · rw [← mem_iff_testBit, ← mem_iff_testBit, hmat p h]
      · rw [← mem_iff_testBit, ← mem_iff_testBit, mem_ge hqm h, mem_ge hinc h]
    subst this
    exact List.contains_iff_mem.1 hm

/-- the property certified for the subtree at (k, inc) -/
def PQ (E : Nat) (cores survs : List Nat) (k inc : Nat) : Prop :=
  ∀ qm, qm < 2 ^ 21 → (∀ p < k, mem qm p = mem inc p) → popc 21 qm = E → sortedM qm → GoodQ cores survs qm

theorem PQ_of_chk {E : Nat} {cores survs : List Nat} {t : QT} {k inc : Nat} (hinc : inc < 2 ^ k)
    (h : chkQ E cores survs t k inc = true) : PQ E cores survs k inc :=
  fun qm hqm hmat hE hs => qt_sound E cores survs t k inc hinc h qm hqm hmat hE hs

theorem PQ_node {E : Nat} {cores survs : List Nat} {k inc : Nat} (hinc : inc < 2 ^ k)
    (h0 : PQ E cores survs (k + 1) inc) (h1 : PQ E cores survs (k + 1) (inc ||| 2 ^ k)) : PQ E cores survs k inc := by
  intro qm hqm hmat hE hs
  cases hb : mem qm k
  · refine h0 qm hqm ?_ hE hs
    intro p hp
    rcases Nat.lt_or_ge p k with h | h
    · exact hmat p h
    · have : p = k := by omega
      subst this; rw [hb, mem_ge hinc (Nat.le_refl _)]
  · refine h1 qm hqm ?_ hE hs
    intro p hp
    rw [mem_or, mem_two_pow]
    rcases Nat.lt_or_ge p k with h | h
    · rw [hmat p h]; simp [Nat.ne_of_lt h]
    · have : p = k := by omega
      subst this; simp [hb]

end K4D9P
end
