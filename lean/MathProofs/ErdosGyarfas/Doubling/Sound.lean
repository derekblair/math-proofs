import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import MathProofs.ErdosGyarfas.ParityIdentification
import MathProofs.ErdosGyarfas.Doubling.Kernel

/-!
# Soundness of the doubling-density certificate checker

An *ordered graph* is a function `E : ℕ → ℕ → Bool` read on the initial
segment `0, …, j-1`. It is `Valid` when it is symmetric, irreflexive and
every vertex has at most two earlier neighbours; its `deficit` is
`∑_{v<j} (2 - earlier v)`. `CFree E j` says that the graph has no cycle of
length `4` or `8` (cycles in the sense of `EGIdentification.Cycle`).

`Covered D j R N` says that every valid `C₄`/`C₈`-free ordered graph on `j`
vertices with deficit at most `D` contains, up to an injective relabelling,
one of the `N` level-`j` representatives stored in `R`, with the same
deficit. `covered_step` shows that one successful level check
(`EGDoubling.Cert.groupOK` for every group) carries `Covered` from level `j`
to level `j+1`; `covered_zero` starts the induction and `covered_final`
reads off a deficit bound when a level has no representatives.
-/

namespace EGDoubling

open EGIdentification EGDoubling.Cert

/-! ## Ordered graphs on initial segments -/

/-- The graph read from `E` on the vertices `0, …, j-1`. -/
def Gr (E : ℕ → ℕ → Bool) (j : ℕ) (x y : ℕ) : Prop := x < j ∧ y < j ∧ E x y = true

/-- The number of neighbours of `v` among `0, …, v-1`. -/
def earlier (E : ℕ → ℕ → Bool) (v : ℕ) : ℕ :=
  ((Finset.range v).filter (fun u => E u v = true)).card

/-- The deficit `∑_{v<j} (2 - earlier v)` of the ordering `0, …, j-1`. -/
def deficit (E : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => deficit E j + (2 - earlier E j)

/-- A simple graph on `0, …, j-1` in which every vertex has at most two
earlier neighbours. -/
structure Valid (E : ℕ → ℕ → Bool) (j : ℕ) : Prop where
  symm : ∀ x y, x < j → y < j → E x y = E y x
  irrefl : ∀ x, x < j → E x x = false
  two : ∀ v, v < j → earlier E v ≤ 2

/-- No cycle of length `4` or `8` on `0, …, j-1`. -/
def CFree (E : ℕ → ℕ → Bool) (j : ℕ) : Prop := ¬ Cycle (Gr E j) 4 ∧ ¬ Cycle (Gr E j) 8

theorem Valid.mono {E : ℕ → ℕ → Bool} {j k : ℕ} (h : Valid E k) (hjk : j ≤ k) : Valid E j :=
  ⟨fun x y hx hy => h.symm x y (by omega) (by omega), fun x hx => h.irrefl x (by omega),
    fun v hv => h.two v (by omega)⟩

theorem gr_cycle_mono {E : ℕ → ℕ → Bool} {j k n : ℕ} (hjk : j ≤ k) (h : Cycle (Gr E j) n) :
    Cycle (Gr E k) n :=
  subgraph_cycle (Gr E j) (Gr E k) id
    ⟨fun _ _ h => h, fun _ _ h => ⟨Nat.lt_of_lt_of_le h.1 hjk, Nat.lt_of_lt_of_le h.2.1 hjk, h.2.2⟩⟩
    n h

theorem CFree.mono {E : ℕ → ℕ → Bool} {j k : ℕ} (h : CFree E k) (hjk : j ≤ k) : CFree E j :=
  ⟨fun hc => h.1 (gr_cycle_mono hjk hc), fun hc => h.2 (gr_cycle_mono hjk hc)⟩

theorem deficit_mono (E : ℕ → ℕ → Bool) {j k : ℕ} (hjk : j ≤ k) : deficit E j ≤ deficit E k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge k j with h | h
    · have : j = k + 1 := by omega
      subst this; exact le_rfl
    · exact le_trans (ih h) (by simp only [deficit]; omega)

/-! ## Bit lemmas -/

theorem bt_eq (m i : ℕ) : bt m i = m.testBit i := by
  have h : Nat.land 1 (Nat.shiftRight m i) = (m >>> i) % 2 := Nat.one_and_eq_mod_two _
  have e1 : bt m i = Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 1 := rfl
  have e2 : m.testBit i = (Nat.land 1 (Nat.shiftRight m i) != 0) := rfl
  rw [e1, e2, h]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h2 | h2 <;> rw [h2] <;> rfl

theorem pow2_eq (k : ℕ) : pow2 k = 2 ^ k := by
  show 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem bt_lor (a b i : ℕ) : bt (Nat.lor a b) i = (bt a i || bt b i) := by
  rw [bt_eq, bt_eq, bt_eq]; exact Nat.testBit_or a b i

theorem bt_land (a b i : ℕ) : bt (Nat.land a b) i = (bt a i && bt b i) := by
  rw [bt_eq, bt_eq, bt_eq]; exact Nat.testBit_and a b i

theorem bt_pow2 (k i : ℕ) : bt (pow2 k) i = decide (k = i) := by
  rw [bt_eq, pow2_eq, Nat.testBit_two_pow]

theorem bt_zero (i : ℕ) : bt 0 i = false := by
  rw [bt_eq, Nat.zero_testBit]

theorem bt_row (S j u c : ℕ) : bt (row S j u) c = (decide (c < j) && adj S j u c) := by
  have e : row S j u = (S >>> (u * j)) % 2 ^ j := by
    show Nat.mod (Nat.shiftRight S (Nat.mul u j)) (pow2 j) = _
    rw [pow2_eq]; rfl
  rw [e, bt_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  show (decide (c < j) && S.testBit (u * j + c)) = (decide (c < j) && bt S (u * j + c))
  rw [bt_eq]

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  simpa [Nat.blt_eq] using h

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa [Nat.blt_eq] using hb) h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  simpa [Nat.blt_eq] using h

theorem ne_zero_of_beq {a : ℕ} (h : Nat.beq a 0 = false) : a ≠ 0 := by
  intro h0; subst h0; simp at h

theorem bt_key_pair {a b u : ℕ} (h : bt (Nat.lor (pow2 a) (pow2 b)) u = true) : u = a ∨ u = b := by
  rw [bt_lor, bt_pow2, bt_pow2] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem bt_key_single {a u : ℕ} (h : bt (pow2 a) u = true) : u = a := by
  rw [bt_pow2] at h
  simp only [decide_eq_true_eq] at h
  exact h.symm

/-! ## The certificate primitives -/

theorem c4bad_sound {S j a b : ℕ} (h : c4bad S j a b = true) :
    ∃ c, c < j ∧ adj S j a c = true ∧ adj S j b c = true := by
  have h' : Nat.beq (Nat.land (row S j a) (row S j b)) 0 = false := by
    simpa [c4bad] using h
  obtain ⟨c, hc⟩ := Nat.exists_testBit_of_ne_zero (ne_zero_of_beq h')
  rw [← bt_eq, bt_land, bt_row, bt_row] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨c, hc.1.1, hc.1.2, hc.2.2⟩

theorem wchk_sound (S j b : ℕ) : ∀ (k w u used : ℕ), wchk S j b k w u used = true →
    ∃ zs : List ℕ, zs.length = k ∧ Walk (fun x y => adj S j x y = true) u zs b ∧ zs.Nodup ∧
      ∀ z ∈ zs, z < j ∧ bt used z = false
  | 0, w, u, used, h => ⟨[], rfl, h, List.nodup_nil, by simp⟩
  | k+1, w, u, used, h => by
    have h' : (Nat.blt (Nat.mod w 16) j = true ∧ bt used (Nat.mod w 16) = false) ∧
        adj S j u (Nat.mod w 16) = true ∧
        wchk S j b k (Nat.shiftRight w 4) (Nat.mod w 16)
          (Nat.lor used (pow2 (Nat.mod w 16))) = true := by
      simpa [wchk, Bool.and_eq_true, and_assoc] using h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
    obtain ⟨zs, hlen, hw, hnd, hz⟩ := wchk_sound S j b k _ _ _ h4
    refine ⟨Nat.mod w 16 :: zs, by simp [hlen], ⟨h3, hw⟩, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
      have := (hz _ hm).2
      rw [bt_lor, bt_pow2] at this
      simp at this
    · intro z hz'
      rcases List.mem_cons.1 hz' with rfl | hm
      · exact ⟨lt_of_blt h1, h2⟩
      · have := hz z hm
        rw [bt_lor] at this
        simp only [Bool.or_eq_false_iff] at this
        exact ⟨this.1, this.2.1⟩

theorem injChk_sound (c n : ℕ) : ∀ (i used : ℕ), injChk c n i used = true →
    (∀ x, x < i → nib c x < n ∧ bt used (nib c x) = false) ∧
    (∀ x y, x < i → y < i → nib c x = nib c y → x = y)
  | 0, _, _ => ⟨fun x hx => absurd hx (Nat.not_lt_zero x), fun x _ hx => absurd hx (Nat.not_lt_zero x)⟩
  | i+1, used, h => by
    have h' : (Nat.blt (nib c i) n = true ∧ bt used (nib c i) = false) ∧
        injChk c n i (Nat.lor used (pow2 (nib c i))) = true := by
      simpa [injChk, Bool.and_eq_true] using h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    obtain ⟨ih1, ih2⟩ := injChk_sound c n i _ h3
    have key : ∀ x, x < i → nib c x < n ∧ bt used (nib c x) = false ∧ nib c x ≠ nib c i := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := ih1 x hx
      rw [bt_lor, bt_pow2] at hx2
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx2
      exact ⟨hx1, hx2.1, fun h => hx2.2 h.symm⟩
    refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · rcases Nat.lt_or_ge x i with hxi | hxi
      · exact ⟨(key x hxi).1, (key x hxi).2.1⟩
      · have : x = i := by omega
        subst this; exact ⟨lt_of_blt h1, h2⟩
    · rcases Nat.lt_or_ge x i with hxi | hxi <;> rcases Nat.lt_or_ge y i with hyi | hyi
      · exact ih2 x y hxi hyi hxy
      · have : y = i := by omega
        subst this; exact absurd hxy (key x hxi).2.2
      · have : x = i := by omega
        subst this; exact absurd hxy.symm (key y hyi).2.2
      · omega

theorem edgeChk_sound (S j K tau E2 : ℕ) : ∀ i, edgeChk S j K tau E2 i = true →
    ∀ e, e < i → extAdj S j K (nib tau (ex E2 e)) (nib tau (ey E2 e)) = true
  | 0, _, e, he => absurd he (Nat.not_lt_zero e)
  | i+1, h, e, he => by
    have h' : extAdj S j K (nib tau (ex E2 i)) (nib tau (ey E2 i)) = true ∧
        edgeChk S j K tau E2 i = true := by
      simpa [edgeChk, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge e i with hei | hei
    · exact edgeChk_sound S j K tau E2 i h'.2 e hei
    · have : e = i := by omega
      subst this; exact h'.1

theorem matAux_bit (E j : ℕ) : ∀ (i M p : ℕ), bt (matAux E j i M) p = true →
    bt M p = true ∨ ∃ e, e < i ∧ ex E e < j ∧ ey E e < j ∧
      (p = ex E e * j + ey E e ∨ p = ey E e * j + ex E e)
  | 0, M, p, h => Or.inl h
  | i+1, M, p, h => by
    rcases matAux_bit E j i _ p h with h1 | ⟨e, he, h2⟩
    · by_cases hc : (Nat.blt (ex E i) j && Nat.blt (ey E i) j) = true
      · rw [hc, Bool.cond_true, bt_lor, bt_lor, bt_pow2, bt_pow2] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        simp only [Bool.and_eq_true] at hc
        rcases h1 with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, lt_of_blt hc.1, lt_of_blt hc.2, Or.inl h1.symm⟩
        · exact Or.inr ⟨i, by omega, lt_of_blt hc.1, lt_of_blt hc.2, Or.inr h1.symm⟩
      · rw [Bool.not_eq_true] at hc
        rw [hc, Bool.cond_false] at h1
        exact Or.inl h1
    · exact Or.inr ⟨e, by omega, h2⟩

theorem pair_inj {n x y x' y' : ℕ} (hy : y < n) (hy' : y' < n) (h : x * n + y = x' * n + y') :
    x = x' ∧ y = y' := by
  have hn : 0 < n := by omega
  have hmod : y = y' := by
    have h1 : (x * n + y) % n = (x' * n + y') % n := by rw [h]
    rwa [Nat.mul_comm x, Nat.mul_comm x', Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at h1
  subst hmod
  have : x * n = x' * n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hn this, rfl⟩

theorem mat_adj {E2 n x y : ℕ} (_hx : x < n) (hy : y < n) (h : adj (mat E2 n) n x y = true) :
    ∃ e, e < ecount E2 ∧ ex E2 e < n ∧ ey E2 e < n ∧
      ((ex E2 e = x ∧ ey E2 e = y) ∨ (ex E2 e = y ∧ ey E2 e = x)) := by
  rcases matAux_bit E2 n (ecount E2) 0 (x * n + y) h with h0 | ⟨e, he, hex, hey, hp⟩
  · rw [bt_zero] at h0; exact absurd h0 (by simp)
  · refine ⟨e, he, hex, hey, ?_⟩
    rcases hp with hp | hp
    · obtain ⟨h1, h2⟩ := pair_inj hy hey hp
      exact Or.inl ⟨h1.symm, h2.symm⟩
    · obtain ⟨h1, h2⟩ := pair_inj hy hex hp
      exact Or.inr ⟨h2.symm, h1.symm⟩

/-! ## Loop soundness -/

theorem acceptOK_sound {S j d K cost : ℕ} {R' : List ℕ} {N' c : ℕ}
    (h : acceptOK S j d K cost R' N' c = true) :
    ∃ t, t < N' ∧ ∃ tau, injChk tau (j+1) (j+1) 0 = true ∧
      defOf (slotAt R' (j+1) t) = d + cost ∧
      edgeChk S j K tau (slotAt R' (j+1) t) (ecount (slotAt R' (j+1) t)) = true := by
  have h' : Nat.blt (Nat.mod c 4096) N' = true ∧
      (injChk (Nat.shiftRight c 12) (Nat.add j 1) (Nat.add j 1) 0 = true ∧
        Nat.beq (defOf (slotAt R' (Nat.add j 1) (Nat.mod c 4096))) (Nat.add d cost) = true) ∧
      edgeChk S j K (Nat.shiftRight c 12) (slotAt R' (Nat.add j 1) (Nat.mod c 4096))
        (ecount (slotAt R' (Nat.add j 1) (Nat.mod c 4096))) = true := by
    simpa only [acceptOK, acceptCore, Bool.and_eq_true] using h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h'
  exact ⟨Nat.mod c 4096, lt_of_blt h1, Nat.shiftRight c 12, h2, Nat.eq_of_beq_eq_true h3, h4⟩

theorem pairRec_sound {S j d : ℕ} {R' : List ℕ} {N' C a b cur : ℕ}
    (h : (pairRec S j d R' N' C a b cur).isSome) :
    (∃ w, wchk S j b 5 w a (Nat.lor (pow2 a) (pow2 b)) = true) ∨
    ∃ c, acceptOK S j d (Nat.lor (pow2 a) (pow2 b)) 0 R' N' c = true := by
  unfold pairRec at h
  cases hb : bt C cur
  · rw [hb, Bool.cond_false] at h
    cases ha : acceptOK S j d (Nat.lor (pow2 a) (pow2 b)) 0 R' N'
        (field C (Nat.add cur 1) (acceptW j))
    · rw [ha, Bool.cond_false] at h; exact absurd h (by simp)
    · exact Or.inr ⟨_, ha⟩
  · rw [hb, Bool.cond_true] at h
    cases hw : wchk S j b 5 (field C (Nat.add cur 1) 20) a (Nat.lor (pow2 a) (pow2 b))
    · rw [hw, Bool.cond_false] at h; exact absurd h (by simp)
    · exact Or.inl ⟨_, hw⟩

theorem pairLoop_sound (S j d : ℕ) (R' : List ℕ) (N' C a : ℕ) :
    ∀ (fuel b cur cur' : ℕ), pairLoop S j d R' N' C a fuel b cur = some cur' →
      ∀ b', b ≤ b' → b' < b + fuel →
        c4bad S j a b' = true ∨ ∃ c, (pairRec S j d R' N' C a b' c).isSome
  | 0, b, cur, cur', _, b', h1, h2 => by omega
  | fuel+1, b, cur, cur', h, b', h1, h2 => by
    simp only [pairLoop] at h
    cases hc : c4bad S j a b
    · rw [hc, Bool.cond_false] at h
      cases hr : pairRec S j d R' N' C a b cur with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some c' =>
        rw [hr] at h
        rcases Nat.lt_or_ge b b' with hbb | hbb
        · exact pairLoop_sound S j d R' N' C a fuel _ _ _ h b' (by simp only [Nat.add_eq]; omega)
            (by simp only [Nat.add_eq]; omega)
        · have : b' = b := by omega
          subst this; exact Or.inr ⟨cur, by rw [hr]; rfl⟩
    · rw [hc, Bool.cond_true] at h
      rcases Nat.lt_or_ge b b' with hbb | hbb
      · exact pairLoop_sound S j d R' N' C a fuel _ _ _ h b' (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq]; omega)
      · have : b' = b := by omega
        subst this; exact Or.inl hc

theorem aLoop_sound (S j d : ℕ) (R' : List ℕ) (N' C : ℕ) :
    ∀ (fuel a cur cur' : ℕ), aLoop S j d R' N' C fuel a cur = some cur' →
      ∀ a', a ≤ a' → a' < a + fuel →
        ∃ c c', pairLoop S j d R' N' C a' (Nat.sub j (Nat.add a' 1)) (Nat.add a' 1) c = some c'
  | 0, a, cur, cur', _, a', h1, h2 => by omega
  | fuel+1, a, cur, cur', h, a', h1, h2 => by
    simp only [aLoop] at h
    cases hp : pairLoop S j d R' N' C a (Nat.sub j (Nat.add a 1)) (Nat.add a 1) cur with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some c' =>
      rw [hp] at h
      rcases Nat.lt_or_ge a a' with haa | haa
      · exact aLoop_sound S j d R' N' C fuel _ _ _ h a' (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq]; omega)
      · have : a' = a := by omega
        subst this; exact ⟨cur, c', hp⟩

theorem singleLoop_sound (S j d : ℕ) (R' : List ℕ) (N' C : ℕ) :
    ∀ (fuel a cur cur' : ℕ), singleLoop S j d R' N' C fuel a cur = some cur' →
      ∀ a', a ≤ a' → a' < a + fuel →
        ∃ c, acceptOK S j d (pow2 a') 1 R' N' c = true
  | 0, a, cur, cur', _, a', h1, h2 => by omega
  | fuel+1, a, cur, cur', h, a', h1, h2 => by
    simp only [singleLoop] at h
    cases ha : acceptOK S j d (pow2 a) 1 R' N' (field C cur (acceptW j))
    · rw [ha, Bool.cond_false] at h; exact absurd h (by simp)
    · rw [ha, Bool.cond_true] at h
      rcases Nat.lt_or_ge a a' with haa | haa
      · exact singleLoop_sound S j d R' N' C fuel _ _ _ h a' (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq]; omega)
      · have : a' = a := by omega
        subst this; exact ⟨_, ha⟩

/-- What a successful check of one representative provides. -/
structure RepOK (S j d D : ℕ) (R' : List ℕ) (N' : ℕ) : Prop where
  pairs : ∀ a b, a < b → b < j → c4bad S j a b = true ∨
    (∃ w, wchk S j b 5 w a (Nat.lor (pow2 a) (pow2 b)) = true) ∨
    ∃ c, acceptOK S j d (Nat.lor (pow2 a) (pow2 b)) 0 R' N' c = true
  singles : d + 1 ≤ D → ∀ a, a < j → ∃ c, acceptOK S j d (pow2 a) 1 R' N' c = true
  empty : d + 2 ≤ D → ∃ c, acceptOK S j d 0 2 R' N' c = true

theorem repCheck_sound {S j d D : ℕ} {R' : List ℕ} {N' C cur c : ℕ}
    (h : repCheck S j d D R' N' C cur = some c) : RepOK S j d D R' N' := by
  unfold repCheck at h
  cases h1 : aLoop S j d R' N' C j 0 cur with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some c1 =>
    rw [h1] at h
    simp only at h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hbj
      obtain ⟨c0, c0', hp⟩ := aLoop_sound S j d R' N' C j 0 cur c1 h1 a (Nat.zero_le a) (by omega)
      rcases pairLoop_sound S j d R' N' C a _ _ _ _ hp b (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq, Nat.sub_eq]; omega) with hb | ⟨c2, hc2⟩
      · exact Or.inl hb
      · exact Or.inr (pairRec_sound hc2)
    · intro hd a ha
      have hd' : Nat.ble (Nat.add d 1) D = true := by simpa [Nat.ble_eq] using hd
      rw [hd', Bool.cond_true] at h
      cases hs : singleLoop S j d R' N' C j 0 c1 with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some c2 => exact singleLoop_sound S j d R' N' C j 0 c1 c2 hs a (Nat.zero_le a) (by omega)
    · intro hd
      have hd1 : Nat.ble (Nat.add d 1) D = true := by simpa [Nat.ble_eq] using (by omega : d + 1 ≤ D)
      have hd2 : Nat.ble (Nat.add d 2) D = true := by simpa [Nat.ble_eq] using hd
      rw [hd1, Bool.cond_true] at h
      cases hs : singleLoop S j d R' N' C j 0 c1 with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some c2 =>
        rw [hs] at h
        simp only at h
        rw [hd2, Bool.cond_true] at h
        unfold emptyRec at h
        cases he : acceptOK S j d 0 2 R' N' (field C c2 (acceptW j))
        · rw [he, Bool.cond_false] at h; exact absurd h (by simp)
        · exact ⟨_, he⟩

theorem groupLoop_sound (j D : ℕ) (R R' : List ℕ) (N' C : ℕ) :
    ∀ (cnt t cur cur' : ℕ), groupLoop j D R R' N' C cnt t cur = some cur' →
      ∀ t', t ≤ t' → t' < t + cnt →
        RepOK (mat (slotAt R j t') j) j (defOf (slotAt R j t')) D R' N'
  | 0, t, cur, cur', _, t', h1, h2 => by omega
  | cnt+1, t, cur, cur', h, t', h1, h2 => by
    simp only [groupLoop] at h
    cases hr : repCheck (mat (slotAt R j t) j) j (defOf (slotAt R j t)) D R' N' C cur with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some c' =>
      rw [hr] at h
      rcases Nat.lt_or_ge t t' with htt | htt
      · exact groupLoop_sound j D R R' N' C cnt _ _ _ h t' (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq]; omega)
      · have : t' = t := by omega
        subst this; exact repCheck_sound hr

theorem groupOK_sound {j D : ℕ} {R : List ℕ} {N : ℕ} {R' : List ℕ} {N' : ℕ} {C : List ℕ}
    (hc : ∀ g, g < (N + 7) / 8 → groupOK j D R N R' N' C g = true) (t : ℕ) (ht : t < N) :
    RepOK (mat (slotAt R j t) j) j (defOf (slotAt R j t)) D R' N' := by
  have hg := hc (t / 8) (by omega)
  unfold groupOK at hg
  rcases hgl : groupLoop j D R R' N' (C.getD (t / 8) 0) (min 8 (Nat.sub N (Nat.mul 8 (t / 8))))
      (Nat.mul 8 (t / 8)) 0 with _ | c
  · rw [hgl] at hg; exact absurd hg (by simp)
  · exact groupLoop_sound j D R R' N' _ _ _ _ _ hgl t (by simp only [Nat.mul_eq]; omega)
      (by simp only [Nat.mul_eq, Nat.sub_eq]; omega)


/-! ## Ranges of groups -/

theorem rangeOK_sound {f : ℕ → Bool} {lo : ℕ} : ∀ k, rangeOK f lo k = true →
    ∀ g, lo ≤ g → g < lo + k → f g = true
  | 0, _, g, h1, h2 => by omega
  | k+1, h, g, h1, h2 => by
    have h' : f (Nat.add lo k) = true ∧ rangeOK f lo k = true := by
      simpa only [rangeOK, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge g (lo + k) with hg | hg
    · exact rangeOK_sound k h'.2 g h1 hg
    · have : g = lo + k := by omega
      subst this; exact h'.1

/-- Two adjacent ranges of groups. -/
theorem groups_append {f : ℕ → Bool} {a b c : ℕ} (h1 : ∀ g, a ≤ g → g < b → f g = true)
    (h2 : ∀ g, b ≤ g → g < c → f g = true) : ∀ g, a ≤ g → g < c → f g = true :=
  fun g ha hc => if hb : g < b then h1 g ha hb else h2 g (Nat.le_of_not_lt hb) hc

/-! ## The semantic level step -/

/-- Every valid `C₄`/`C₈`-free ordered graph on `j` vertices with deficit at
most `D` contains one of the level-`j` representatives (up to an injective
relabelling), with the same deficit. -/
def Covered (D j : ℕ) (R : List ℕ) (N : ℕ) : Prop :=
  ∀ E : ℕ → ℕ → Bool, Valid E j → CFree E j → deficit E j ≤ D →
    ∃ t, t < N ∧ ∃ ρ : ℕ → ℕ, (∀ x, x < j → ρ x < j) ∧
      (∀ x y, x < j → y < j → ρ x = ρ y → x = y) ∧
      (∀ x y, x < j → y < j → adj (mat (slotAt R j t) j) j x y = true → E (ρ x) (ρ y) = true) ∧
      deficit E j = defOf (slotAt R j t)

theorem covered_zero (D : ℕ) (R : List ℕ) (N : ℕ) (hN : 0 < N) (hd : defOf (slotAt R 0 0) = 0) :
    Covered D 0 R N := by
  intro E _ _ _
  exact ⟨0, hN, id, fun x hx => absurd hx (Nat.not_lt_zero x),
    fun x _ hx => absurd hx (Nat.not_lt_zero x), fun x _ hx => absurd hx (Nat.not_lt_zero x),
    by rw [hd]; rfl⟩

theorem covered_final {D K : ℕ} {R : List ℕ} (h : Covered D K R 0) (E : ℕ → ℕ → Bool)
    (hv : Valid E K) (hc : CFree E K) : D < deficit E K := by
  by_contra hd
  obtain ⟨t, ht, _⟩ := h E hv hc (by omega)
  exact absurd ht (Nat.not_lt_zero t)

theorem surj_of_inj {j : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ x, x < j → ρ x < j)
    (hinj : ∀ x y, x < j → y < j → ρ x = ρ y → x = y) :
    ∀ x, x < j → ∃ y, y < j ∧ ρ y = x := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range j)
    (t := Finset.range j) (fun a _ => ρ a)
    (fun a ha => Finset.mem_range.2 (hρ a (Finset.mem_range.1 ha)))
    (fun a b ha hb h => hinj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h) le_rfl x
    (Finset.mem_range.2 hx)
  exact ⟨y, Finset.mem_range.1 hy, hxy.symm⟩

/-- A path through old vertices between two neighbours of the new vertex `j`
closes a cycle through `j`. -/
theorem cycle_through_new {E : ℕ → ℕ → Bool} {j : ℕ} (hv : Valid E (j+1)) {x y : ℕ}
    (hx : x < j) (hy : y < j) (hxy : x ≠ y) (hxj : E x j = true) (hyj : E y j = true)
    (ps : List ℕ) (hw : Walk (Gr E (j+1)) x ps y) (hps : ∀ z ∈ ps, z < j ∧ z ≠ x ∧ z ≠ y)
    (hnd : ps.Nodup) : Cycle (Gr E (j+1)) (ps.length + 3) := by
  refine ⟨by omega, j, x :: (ps ++ [y]), ?_, ?_, by simp⟩
  · refine ⟨⟨by omega, by omega, by rw [hv.symm j x (by omega) (by omega)]; exact hxj⟩, ?_⟩
    exact (walk_splice (Gr E (j+1)) x y j ps []).2 ⟨hw, ⟨by omega, by omega, hyj⟩⟩
  · have hj : j ∉ x :: (ps ++ [y]) := by
      intro hm
      rcases List.mem_cons.1 hm with h | h
      · omega
      · rcases List.mem_append.1 h with h | h
        · have := (hps j h).1; omega
        · rw [List.mem_singleton] at h; omega
    refine List.nodup_cons.2 ⟨hj, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · intro hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact (hps x h).2.1 rfl
      · exact hxy h
    · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton y, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact (hps a ha).2.2 rfl

theorem walk_map_rho {S j n : ℕ} {E : ℕ → ℕ → Bool} {ρ : ℕ → ℕ} (hρ : ∀ x, x < j → ρ x < n)
    (hemb : ∀ x y, x < j → y < j → adj S j x y = true → E (ρ x) (ρ y) = true) :
    ∀ (zs : List ℕ) (u b : ℕ), u < j → b < j → (∀ z ∈ zs, z < j) →
      Walk (fun x y => adj S j x y = true) u zs b → Walk (Gr E n) (ρ u) (zs.map ρ) (ρ b)
  | [], u, b, hu, hb, _, hw => ⟨hρ u hu, hρ b hb, hemb u b hu hb hw⟩
  | z :: zs, u, b, hu, hb, hz, hw => by
    have hzj : z < j := hz z (List.mem_cons_self)
    exact ⟨⟨hρ u hu, hρ z hzj, hemb u z hu hzj hw.1⟩,
      walk_map_rho hρ hemb zs z b hzj hb (fun w hw' => hz w (List.mem_cons_of_mem z hw')) hw.2⟩

/-- Extension of a relabelling by the new vertex `j`. -/
def extendRho (j : ℕ) (ρ : ℕ → ℕ) (u : ℕ) : ℕ := if u < j then ρ u else j

theorem ext_to_E {S j K : ℕ} {E : ℕ → ℕ → Bool} {ρ : ℕ → ℕ} (hv : Valid E (j+1))
    (hemb : ∀ x y, x < j → y < j → adj S j x y = true → E (ρ x) (ρ y) = true)
    (hρ : ∀ x, x < j → ρ x < j)
    (hK : ∀ u, u < j → bt K u = true → E (ρ u) j = true) :
    ∀ u v, u < j + 1 → v < j + 1 → extAdj S j K u v = true →
      E (extendRho j ρ u) (extendRho j ρ v) = true := by
  intro u v hu hv' h
  unfold extAdj at h
  unfold extendRho
  by_cases hu' : u < j <;> by_cases hv'' : v < j
  · rw [blt_true hu', blt_true hv'', Bool.cond_true, Bool.cond_true] at h
    rw [ite_eq_left hu', ite_eq_left hv'']; exact hemb u v hu' hv'' h
  · rw [blt_true hu', blt_false hv'', Bool.cond_true, Bool.cond_false] at h
    rw [ite_eq_left hu', ite_eq_right hv'']; exact hK u hu' h
  · rw [blt_false hu', blt_true hv'', Bool.cond_false, Bool.cond_true] at h
    rw [ite_eq_right hu', ite_eq_left hv'', hv.symm j (ρ v) (by omega) (by have := hρ v hv''; omega)]
    exact hK v hv'' h
  · rw [blt_false hu', blt_false hv'', Bool.cond_false, Bool.cond_false] at h
    exact absurd h (by simp)

/-- An accept record extends the covering relabelling to the next level. -/
theorem accept_extends {S j d K cost D : ℕ} {R' : List ℕ} {N' c : ℕ} {E : ℕ → ℕ → Bool}
    {ρ : ℕ → ℕ} (hv : Valid E (j+1)) (hρ : ∀ x, x < j → ρ x < j)
    (hinj : ∀ x y, x < j → y < j → ρ x = ρ y → x = y)
    (hemb : ∀ x y, x < j → y < j → adj S j x y = true → E (ρ x) (ρ y) = true)
    (hK : ∀ u, u < j → bt K u = true → E (ρ u) j = true)
    (hdef : deficit E (j+1) = d + cost) (_hD : deficit E (j+1) ≤ D)
    (ha : acceptOK S j d K cost R' N' c = true) :
    ∃ t, t < N' ∧ ∃ ρ' : ℕ → ℕ, (∀ x, x < j+1 → ρ' x < j+1) ∧
      (∀ x y, x < j+1 → y < j+1 → ρ' x = ρ' y → x = y) ∧
      (∀ x y, x < j+1 → y < j+1 → adj (mat (slotAt R' (j+1) t) (j+1)) (j+1) x y = true →
        E (ρ' x) (ρ' y) = true) ∧
      deficit E (j+1) = defOf (slotAt R' (j+1) t) := by
  obtain ⟨t, ht, tau, hinjc, hdt, hedge⟩ := acceptOK_sound ha
  obtain ⟨htau1, htau2⟩ := injChk_sound tau (j+1) (j+1) 0 hinjc
  have hext := ext_to_E hv hemb hρ hK
  have hrho' : ∀ x, x < j + 1 → extendRho j ρ x < j + 1 := by
    intro x hx; unfold extendRho
    split_ifs with h
    · have := hρ x h; omega
    · omega
  refine ⟨t, ht, fun u => extendRho j ρ (nib tau u), fun x hx => hrho' _ (htau1 x hx).1, ?_, ?_,
    by rw [hdef, hdt]⟩
  · intro x y hx hy hxy
    apply htau2 x y hx hy
    have hx' := (htau1 x hx).1
    have hy' := (htau1 y hy).1
    simp only [extendRho] at hxy
    by_cases h1 : nib tau x < j <;> by_cases h2 : nib tau y < j
    · rw [ite_eq_left h1, ite_eq_left h2] at hxy; exact hinj _ _ h1 h2 hxy
    · rw [ite_eq_left h1, ite_eq_right h2] at hxy; have := hρ _ h1; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at hxy; have := hρ _ h2; omega
    · omega
  · intro x y hx hy hadj
    obtain ⟨e, he, hex, hey, hxy⟩ := mat_adj hx hy hadj
    have h1 := edgeChk_sound S j K tau _ _ hedge e he
    have hE := hext _ _ (htau1 _ hex).1 (htau1 _ hey).1 h1
    rcases hxy with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3] at hE; exact hE
    · rw [h2, h3] at hE
      rw [hv.symm _ _ (hrho' _ (htau1 x hx).1) (hrho' _ (htau1 y hy).1)]
      exact hE

/-- One successful level check carries the covering property up one level. -/
theorem covered_step {j D : ℕ} {R : List ℕ} {N : ℕ} {R' : List ℕ} {N' : ℕ} {C : List ℕ}
    (hc : ∀ g, g < (N + 7) / 8 → groupOK j D R N R' N' C g = true) (hcov : Covered D j R N) :
    Covered D (j+1) R' N' := by
  intro E hv hcf hD
  have hv' : Valid E j := hv.mono (by omega)
  have hcf' : CFree E j := hcf.mono (by omega)
  have hdj : deficit E (j+1) = deficit E j + (2 - earlier E j) := rfl
  obtain ⟨t, ht, ρ, hρ, hinj, hemb, hdef⟩ := hcov E hv' hcf' (by omega)
  have hrep := groupOK_sound hc t ht
  set S := mat (slotAt R j t) j with hS
  set d := defOf (slotAt R j t) with hd
  have hsurj := surj_of_inj hρ hinj
  set Nb := (Finset.range j).filter (fun u => E u j = true) with hNb
  have hmemN : ∀ u, u ∈ Nb ↔ u < j ∧ E u j = true := by
    intro u; simp [hNb]
  have hcard : Nb.card = earlier E j := rfl
  have htwo : Nb.card ≤ 2 := by rw [hcard]; exact hv.two j (by omega)
  -- membership of `ρ`-images in `Nb`
  have hirr : ∀ x y, x < j + 1 → y < j + 1 → E x y = true → x ≠ y := by
    intro x y hx hy hxy hxy'
    subst hxy'
    rw [hv.irrefl x hx] at hxy; exact absurd hxy (by simp)
  interval_cases hk : Nb.card
  · -- isolated new vertex
    have hNe : Nb = ∅ := Finset.card_eq_zero.1 hk
    have hdD : d + 2 ≤ D := by omega
    obtain ⟨c, hcc⟩ := hrep.empty hdD
    exact accept_extends hv hρ hinj hemb (fun u _ h => by rw [bt_zero] at h; exact absurd h (by simp))
      (by omega) hD hcc
  · -- one earlier neighbour
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hk
    have hxN : x ∈ Nb := by rw [hx]; exact Finset.mem_singleton_self x
    obtain ⟨hxj, hxE⟩ := (hmemN x).1 hxN
    obtain ⟨y, hyj, hyx⟩ := hsurj x hxj
    have hdD : d + 1 ≤ D := by omega
    obtain ⟨c, hcc⟩ := hrep.singles hdD y hyj
    refine accept_extends hv hρ hinj hemb (fun u _ h => ?_) (by omega) hD hcc
    rw [bt_key_single h, hyx]; exact hxE
  · -- two earlier neighbours
    obtain ⟨x1, x2, hne, hx⟩ := Finset.card_eq_two.1 hk
    have hx1N : x1 ∈ Nb := by rw [hx]; simp
    have hx2N : x2 ∈ Nb := by rw [hx]; simp
    obtain ⟨hx1j, hx1E⟩ := (hmemN x1).1 hx1N
    obtain ⟨hx2j, hx2E⟩ := (hmemN x2).1 hx2N
    obtain ⟨y1, hy1j, hy1⟩ := hsurj x1 hx1j
    obtain ⟨y2, hy2j, hy2⟩ := hsurj x2 hx2j
    have hy12 : y1 ≠ y2 := by intro h; subst h; exact hne (hy1.symm.trans hy2)
    -- order the two preimages
    obtain ⟨a, b, hab, hbj, haE, hbE, hρab⟩ : ∃ a b, a < b ∧ b < j ∧ E (ρ a) j = true ∧
        E (ρ b) j = true ∧ ρ a ≠ ρ b := by
      rcases Nat.lt_or_gt_of_ne hy12 with h | h
      · exact ⟨y1, y2, h, hy2j, by rw [hy1]; exact hx1E, by rw [hy2]; exact hx2E,
          by rw [hy1, hy2]; exact hne⟩
      · exact ⟨y2, y1, h, hy1j, by rw [hy2]; exact hx2E, by rw [hy1]; exact hx1E,
          by rw [hy1, hy2]; exact hne.symm⟩
    have haj : a < j := by omega
    have hρa := hρ a haj
    have hρb := hρ b hbj
    rcases hrep.pairs a b hab hbj with h4 | ⟨w, hw⟩ | ⟨c, hcc⟩
    · -- a common neighbour closes a 4-cycle through the new vertex
      obtain ⟨c0, hc0, hac, hbc⟩ := c4bad_sound h4
      have hE1 := hemb a c0 haj hc0 hac
      have hE2 := hemb b c0 hbj hc0 hbc
      have hρc := hρ c0 hc0
      have hw4 : Walk (Gr E (j+1)) (ρ a) [ρ c0] (ρ b) :=
        ⟨⟨by omega, by omega, hE1⟩, ⟨by omega, by omega,
          by rw [hv.symm _ _ (by omega) (by omega)]; exact hE2⟩⟩
      have hcyc := cycle_through_new hv hρa hρb hρab haE hbE [ρ c0] hw4
        (by
          intro z hz
          simp only [List.mem_singleton] at hz
          subst hz
          exact ⟨hρc, fun h => hirr _ _ (by omega) (by omega) hE1 h.symm,
            fun h => hirr _ _ (by omega) (by omega) hE2 h.symm⟩)
        (List.nodup_singleton _)
      exact absurd hcyc hcf.1
    · -- a path witness closes an 8-cycle through the new vertex
      obtain ⟨zs, hlen, hwz, hnd, hz⟩ := wchk_sound S j b 5 w a _ hw
      have hzj : ∀ z ∈ zs, z < j := fun z hz' => (hz z hz').1
      have hzab : ∀ z ∈ zs, z ≠ a ∧ z ≠ b := by
        intro z hz'
        have := (hz z hz').2
        rw [bt_lor, bt_pow2, bt_pow2] at this
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
        exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩
      have hwm := walk_map_rho (n := j+1) (fun x hx => by have := hρ x hx; omega) hemb zs a b haj
        hbj hzj hwz
      have hcyc := cycle_through_new hv hρa hρb hρab haE hbE (zs.map ρ) hwm
        (by
          intro z hz'
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz'
          exact ⟨hρ z0 (hzj z0 hz0), fun h => (hzab z0 hz0).1 (hinj _ _ (hzj z0 hz0) haj h),
            fun h => (hzab z0 hz0).2 (hinj _ _ (hzj z0 hz0) hbj h)⟩)
        (List.Nodup.map_on (fun p hp q hq hpq => hinj p q (hzj p hp) (hzj q hq) hpq) hnd)
      rw [List.length_map, hlen] at hcyc
      exact absurd hcyc hcf.2
    · refine accept_extends hv hρ hinj hemb (fun u _ h => ?_) (by omega) hD hcc
      rcases bt_key_pair h with rfl | rfl
      · exact haE
      · exact hbE

#print axioms covered_zero
#print axioms covered_step
#print axioms covered_final

end EGDoubling
