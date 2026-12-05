module

public import K4D10S.ChordSound
public import K4D9Z.Chk
public import K4D9B.AttDeg

/-!
K4D9B.DL.Chk — tree checker for B3 item 5 `DeltaLe3` (native, Neon review pending; core Lean). Replaces the design's
`sc_no_2conn_mindeg4` (which does not exist) by a max-degree-normalised tree search: an `n`-vertex Bool graph `g`
(n ≤ 16) with all degrees in `[4, D]` and none of the forbidden structures below does not exist.
Leaves: `.few` (Σ_v (deg + allowed) < 2E, against the edge bound `e(g) ≥ E`), `.lo v` (deg + allowed < 4), `.hi v` (deg > D), `.cyc c` (cycle with 8..n vertices), `.k4 a b` (two disjoint
K₄), `.k53 a b` (K₅ minus at most the pair (a3,a4), disjoint from a K₃ on `b`), `.d7 s` (7 vertices, ≥ 18 edges).
Every leaf test is monotone in the adjacency, so it transfers from the forced edges `A` to `g` (`Inv g A F`).
-/

@[expose] public section
namespace K4D9B.DL
open K4D10S.CS

inductive DT
  | split (v w : Nat) (t1 t2 : DT)
  | lo (v : Nat)
  | hi (v : Nat)
  | cyc (c : List Nat)
  | k4 (a b : List Nat)
  | k53 (a b : List Nat)
  | d7 (s : List Nat)
  | few

/-- all pairs `i < j < m` of positions of `c` adjacent in `f`, except those with `skip i j` -/
def pairsF (f : Nat → Nat → Bool) (c : List Nat) (m : Nat) (skip : Nat → Nat → Bool) : Bool :=
  (List.range m).all (fun i => (List.range m).all (fun j => !(decide (i < j)) || skip i j || f (c.getD i 0) (c.getD j 0)))

def cycF (n : Nat) (f : Nat → Nat → Bool) (c : List Nat) : Bool :=
  decide (8 ≤ c.length) && decide (c.length ≤ n) && nodupB c && c.all (· < n) &&
    (List.range c.length).all (fun i => f (c.getD i 0) (c.getD ((i + 1) % c.length) 0))

def k4F (n : Nat) (f : Nat → Nat → Bool) (a b : List Nat) : Bool :=
  a.length == 4 && b.length == 4 && nodupB (a ++ b) && (a ++ b).all (· < n) &&
    pairsF f a 4 (fun _ _ => false) && pairsF f b 4 (fun _ _ => false)

def k53F (n : Nat) (f : Nat → Nat → Bool) (a b : List Nat) : Bool :=
  a.length == 5 && b.length == 3 && nodupB (a ++ b) && (a ++ b).all (· < n) &&
    pairsF f a 5 (fun i j => i == 3 && j == 4) && pairsF f b 3 (fun _ _ => false)

def d7F (n : Nat) (f : Nat → Nat → Bool) (s : List Nat) : Bool :=
  s.length == 7 && nodupB s && s.all (· < n) && decide (18 ≤ K4D9Z.ec7f f s)

def chkD (n D E : Nat) : DT → Nat → Nat → Bool
  | .split v w t1 t2, A, F => decide (v < n) && decide (w < n) && chkD n D E t1 (add A v w) F && chkD n D E t2 A (add F v w)
  | .lo v, A, F => decide (v < n) && decide (deg n A v + (allowed n A F v).length < 4)
  | .hi v, A, _ => decide (v < n) && decide (D < deg n A v)
  | .cyc c, A, _ => cycF n (has A) c
  | .k4 a b, A, _ => k4F n (has A) a b
  | .k53 a b, A, _ => k53F n (has A) a b
  | .d7 s, A, _ => d7F n (has A) s
  | .few, A, F => decide (((List.range n).map (fun v => deg n A v + (allowed n A F v).length)).sum < 2 * E)

theorem sum_map_mono : ∀ (l : List Nat) (p q : Nat → Nat), (∀ i ∈ l, p i ≤ q i) → (l.map p).sum ≤ (l.map q).sum
  | [], _, _, _ => by simp
  | a :: t, p, q, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := sum_map_mono t p q (fun i hi => h i (List.mem_cons_of_mem _ hi))
    omega

theorem getD16 {c : List Nat} {n : Nat} (hn : n ≤ 16) (hc : ∀ x ∈ c, x < n) (i : Nat) (hi : i < c.length) :
    c.getD i 0 < 16 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact Nat.lt_of_lt_of_le (hc _ (List.getElem_mem _)) hn

section mono
variable {f f' : Nat → Nat → Bool} (hff : ∀ x y, x < 16 → y < 16 → f x y = true → f' x y = true)
include hff

theorem pairsF_mono {c : List Nat} {m : Nat} {skip : Nat → Nat → Bool} (hm : m ≤ c.length)
    (hc : ∀ i, i < c.length → c.getD i 0 < 16) (h : pairsF f c m skip = true) : pairsF f' c m skip = true := by
  simp only [pairsF, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h ⊢
  intro i hi j hj
  rcases h i hi j hj with h | h
  · exact Or.inl h
  · exact Or.inr (hff _ _ (hc i (by omega)) (hc j (by omega)) h)

theorem cycF_mono {n : Nat} (hn : n ≤ 16) {c : List Nat} (h : cycF n f c = true) : cycF n f' c = true := by
  simp only [cycF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨⟨h8, hl⟩, hnd⟩, hlt⟩, hw⟩ := h
  refine ⟨⟨⟨⟨h8, hl⟩, hnd⟩, hlt⟩, fun i hi => hff _ _ (getD16 hn hlt _ hi) (getD16 hn hlt _ (Nat.mod_lt _ (by omega))) (hw i hi)⟩

theorem k4F_mono {n : Nat} (hn : n ≤ 16) {a b : List Nat} (h : k4F n f a b = true) : k4F n f' a b = true := by
  simp only [k4F, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hnd⟩, hlt⟩, h1⟩, h2⟩ := h
  have hlt' := List.all_eq_true.1 hlt
  have hla : ∀ x ∈ a, x < n := fun x hx => by simpa using hlt' x (List.mem_append_left _ hx)
  have hlb : ∀ x ∈ b, x < n := fun x hx => by simpa using hlt' x (List.mem_append_right _ hx)
  exact ⟨⟨⟨⟨⟨ha, hb⟩, hnd⟩, hlt⟩, pairsF_mono hff (by omega) (fun i hi => getD16 hn hla i hi) h1⟩,
    pairsF_mono hff (by omega) (fun i hi => getD16 hn hlb i hi) h2⟩

theorem k53F_mono {n : Nat} (hn : n ≤ 16) {a b : List Nat} (h : k53F n f a b = true) : k53F n f' a b = true := by
  simp only [k53F, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hnd⟩, hlt⟩, h1⟩, h2⟩ := h
  have hlt' := List.all_eq_true.1 hlt
  have hla : ∀ x ∈ a, x < n := fun x hx => by simpa using hlt' x (List.mem_append_left _ hx)
  have hlb : ∀ x ∈ b, x < n := fun x hx => by simpa using hlt' x (List.mem_append_right _ hx)
  exact ⟨⟨⟨⟨⟨ha, hb⟩, hnd⟩, hlt⟩, pairsF_mono hff (by omega) (fun i hi => getD16 hn hla i hi) h1⟩,
    pairsF_mono hff (by omega) (fun i hi => getD16 hn hlb i hi) h2⟩

theorem ec7f_mono {s : List Nat} (hs : ∀ i, i < 7 → s.getD i 0 < 16) : K4D9Z.ec7f f s ≤ K4D9Z.ec7f f' s := by
  unfold K4D9Z.ec7f
  refine sum_map_mono _ _ _ (fun i hi => K4D9B.filter_len_mono (fun j hj hp => ?_))
  have hi7 := List.mem_range.1 hi
  have hj7 := List.mem_range.1 hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact ⟨hp.1, hff _ _ (hs i hi7) (hs j hj7) hp.2⟩

theorem d7F_mono {n : Nat} (hn : n ≤ 16) {s : List Nat} (h : d7F n f s = true) : d7F n f' s = true := by
  simp only [d7F, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, h18⟩ := h
  have hlt' : ∀ x ∈ s, x < n := fun x hx => by simpa using List.all_eq_true.1 hlt x hx
  exact ⟨⟨⟨hl, hnd⟩, hlt⟩, Nat.le_trans h18 (ec7f_mono hff (fun i hi => getD16 hn hlt' i (by omega)))⟩

end mono

theorem gdeg_le (n : Nat) (hn : n ≤ 16) (g : Nat → Nat → Bool) (hloop : ∀ a, g a a = false) {A F : Nat}
    (hI : Inv g A F) (v : Nat) (hvn : v < n) :
    ((List.range n).filter (g v)).length ≤ deg n A v + (allowed n A F v).length := by
  have hcount := len_filter_le_add (List.range n) (g v) (fun w => has A v w)
    (fun w => w != v && !has A v w && !has F v w) (by
      intro w hw hg
      have hwn : w < 16 := Nat.lt_of_lt_of_le (List.mem_range.1 hw) hn
      have hv16 : v < 16 := Nat.lt_of_lt_of_le hvn hn
      cases hA : has A v w with
      | true => exact Or.inl rfl
      | false =>
        right
        have hF : has F v w = false := by
          cases hF' : has F v w with
          | false => rfl
          | true => have := (hI v w hv16 hwn).2 hF'; rw [this] at hg; exact absurd hg (by decide)
        have hwv : (w != v) = true := by
          cases e : (w != v) with
          | true => rfl
          | false =>
            have : w = v := by simpa using e
            subst this; rw [hloop] at hg; exact absurd hg (by decide)
        simp [hwv, hF])
  unfold deg allowed
  exact hcount

/-- **DeltaLe3 tree soundness**: a checked tree refutes every `g ⊇ A`, `g ∩ F = ∅` with degrees in `[4, D]` and none
of the forbidden structures -/
theorem chkD_sound (n D E : Nat) (hn : n ≤ 16) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hloop : ∀ a, g a a = false) (hlo : ∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length)
    (hhi : ∀ v, v < n → ((List.range n).filter (g v)).length ≤ D)
    (hcyc : ∀ c, cycF n g c = true → False) (hk4 : ∀ a b, k4F n g a b = true → False)
    (hk53 : ∀ a b, k53F n g a b = true → False) (hd7 : ∀ s, d7F n g s = true → False)
    (hE : 2 * E ≤ ((List.range n).map (fun v => ((List.range n).filter (g v)).length)).sum) :
    ∀ (t : DT) (A F : Nat), Inv g A F → chkD n D E t A F = true → False := by
  intro t
  induction t with
  | split v w t1 t2 ih1 ih2 =>
    intro A F hI h
    simp only [chkD, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hvn, hwn⟩, h1⟩, h2⟩ := h
    exact K4D10S.CS.split_comb g hsym (Nat.lt_of_lt_of_le hvn hn) (Nat.lt_of_lt_of_le hwn hn)
      (fun hI' => ih1 _ _ hI' h1) (fun hI' => ih2 _ _ hI' h2) hI
  | lo v =>
    intro A F hI h
    simp only [chkD, Bool.and_eq_true, decide_eq_true_eq] at h
    have := gdeg_le n hn g hloop hI v h.1
    have := hlo v h.1
    omega
  | few =>
    intro A F hI h
    simp only [chkD, decide_eq_true_eq] at h
    have := sum_map_mono (List.range n) _ _ (fun v hv => gdeg_le n hn g hloop hI v (List.mem_range.1 hv))
    omega
  | hi v =>
    intro A F hI h
    simp only [chkD, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hvn, hlt⟩ := h
    have hv16 : v < 16 := Nat.lt_of_lt_of_le hvn hn
    have hm : deg n A v ≤ ((List.range n).filter (g v)).length := K4D9B.filter_len_mono (fun w hw hA =>
      (hI v w hv16 (Nat.lt_of_lt_of_le (List.mem_range.1 hw) hn)).1 hA)
    have := hhi v hvn
    omega
  | cyc c =>
    intro A F hI h
    exact hcyc c (cycF_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | k4 a b =>
    intro A F hI h
    exact hk4 a b (k4F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | k53 a b =>
    intro A F hI h
    exact hk53 a b (k53F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | d7 s =>
    intro A F hI h
    exact hd7 s (d7F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)

end K4D9B.DL
end
