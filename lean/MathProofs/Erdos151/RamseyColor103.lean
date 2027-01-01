import MathProofs.Erdos151.RamseyColor102

/-! A form of the colour-bounded spoke check of RamseyColor102 that the
kernel of Lean can decide on a table of several hundred maximal rows.

Three things differ from RamseyColor102, and each is forced by a
measurement recorded in VERIFY-179.

* The greedy colouring finds its candidates by scanning the positions
from the top instead of taking `Nat.log2`. The kernel has no accelerated
`Nat.log2`; on a mask of several hundred bits each call unfolds into
hundreds of divisions and cached terms. A scan is one shift and one test
per position.
* The disjointness masks are a list, `maskList xs xs`, computed once.
There the mask of a position is a function of the position, `masksOf xs
v`, and the kernel evaluates that function anew at each syntactically
different argument.
* A page states the signatures of a table as an explicit list, so that
the kernel evaluates the rows and the signatures in one declaration and
the masks and the search in another; see `spokeCheck_of_lists`.

The search itself, its colouring order and its soundness argument are
those of RamseyColor102: a certificate of `listCheck` gives `spokeCheck`,
and `Guard100.copy` consumes it unchanged. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.Color103
open Color102

/-! ### The colouring with a halving search for the highest bit -/

/-- The position of the highest set bit of a `Q` with `2^lo ≤ Q < 2^hi`, by
halving the interval `[lo, hi)`. The fuel bounds the number of halvings; a
run without fuel returns `lo` and certifies nothing. -/
def topBit (Q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else if Q >>> (lo + (hi - lo) / 2) ≠ 0 then topBit Q fuel (lo + (hi - lo) / 2) hi
      else topBit Q fuel lo (lo + (hi - lo) / 2)

theorem le_two_pow_sub_one_of_range {Q n : ℕ} (h : ∀ i, Q.testBit i = true → i < n) :
    Q ≤ 2^n - 1 := by
  refine Nat.le_of_testBit (m := 2^n - 1) fun i hi => ?_
  simp only [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (h i hi)

theorem lt_two_pow_of_range {Q n : ℕ} (_hn : 0 < n) (h : ∀ i, Q.testBit i = true → i < n) :
    Q < 2^n := by
  have h1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have := le_two_pow_sub_one_of_range h
  omega

/-- Below `2^(lo+1)` the bit `lo` is set. -/
theorem topBit_base {Q lo : ℕ} (hlo : 2^lo ≤ Q) (hhi : Q < 2 ^ (lo + 1)) :
    Q.testBit lo = true := by
  rw [Nat.pow_succ'] at hhi
  have hdiv : Q / 2 ^ lo = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [← Nat.zero_add lo, ← Nat.testBit_div_two_pow, Nat.testBit_zero, hdiv]
  rfl

theorem topBit_testBit (Q : ℕ) : ∀ (fuel lo hi : ℕ), 2^lo ≤ Q → Q < 2^hi → hi - lo ≤ 2^fuel →
    Q.testBit (topBit Q fuel lo hi) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlo hhi hsize
      rw [topBit]
      have hle : hi ≤ lo + 1 := by omega
      exact topBit_base hlo (by
        calc Q < 2 ^ hi := hhi
          _ ≤ 2 ^ (lo + 1) := Nat.pow_le_pow_right (by omega) hle)
  | succ fuel ih =>
      intro lo hi hlo hhi hsize
      rw [topBit]
      by_cases base : hi ≤ lo + 1
      · rw [ite_eq_left base]
        exact topBit_base hlo (by
          calc Q < 2 ^ hi := hhi
            _ ≤ 2 ^ (lo + 1) := Nat.pow_le_pow_right (by omega) base)
      · rw [ite_eq_right base]
        have hmid1 : lo < lo + (hi - lo) / 2 := by omega
        have hmid2 : lo + (hi - lo) / 2 < hi := by omega
        rw [Nat.pow_succ'] at hsize
        have hpos : 0 < 2 ^ (lo + (hi - lo) / 2) := Nat.two_pow_pos _
        by_cases hshift : Q >>> (lo + (hi - lo) / 2) ≠ 0
        · rw [ite_eq_left hshift]
          refine ih (lo + (hi - lo) / 2) hi ?_ hhi (by omega)
          have h1 : 1 ≤ Q / 2 ^ (lo + (hi - lo) / 2) := by
            rw [← Nat.shiftRight_eq_div_pow]
            exact Nat.pos_of_ne_zero hshift
          exact (Nat.one_le_div_iff hpos).mp h1
        · rw [ite_eq_right hshift]
          refine ih lo (lo + (hi - lo) / 2) hlo ?_ (by omega)
          have h0 : Q / 2 ^ (lo + (hi - lo) / 2) = 0 := by
            rw [← Nat.shiftRight_eq_div_pow]
            exact (by simpa using hshift)
          exact (Nat.div_eq_zero_iff_lt hpos).mp h0

/-- One colour class: take the highest candidate, record it, and drop it
and its neighbours from the candidates. `Q` holds the candidates, `U` the
uncoloured positions and `acc` the members of the class. -/
def grow (m : ℕ → ℕ) (c : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, Q, U, acc => if Q = 0 then some (U, acc) else none
  | fuel+1, Q, U, acc =>
      if Q = 0 then some (U, acc)
      else
        let v := topBit Q 11 0 1024
        grow m c fuel (clear (Q ^^^ 2^v) (m v)) (U ^^^ 2^v) ((v, c) :: acc)

/-- The colour classes in increasing order of colour; the result begins
with the highest colour. `U` is the set of uncoloured positions. -/
def sort (m : ℕ → ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, _, _ => none
  | fuel+1, c, U, acc =>
      if U = 0 then some acc
      else match grow m (c+1) (fuel+1) U U [] with
        | some (U', cls) => sort m fuel (c+1) U' (cls ++ acc)
        | none => none

/-- No clique of size `k` inside the bits of `avail`. A mask with a bit
at 1024 or above gives `false`: the colouring searches for its highest
bit below 1024. -/
def noClique (m : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, avail =>
      if avail < 2^1024 then
        (if avail = 0 then true
        else match sort m 1024 0 avail [] with
          | some order => scan m (fun a => noClique m k a) (k+1) avail order
          | none => false)
      else false

theorem grow_spec (m : ℕ → ℕ) (c : ℕ) (hc : 1 ≤ c) :
    ∀ (v Q U U0 : ℕ) (cls : List (ℕ × ℕ)),
      (∀ i, Q.testBit i = true → U.testBit i = true) →
      (∀ i, U.testBit i = true ↔ U0.testBit i = true ∧ i ∉ cls.map Prod.fst) →
      (∀ i, Q.testBit i = true → ∀ p ∈ cls, (m p.1).testBit i = false) →
      (∀ p ∈ cls, p.2 = c) → (∀ p ∈ cls, U0.testBit p.1 = true) →
      Colors m cls → (∀ i, Q.testBit i = true → i < 1024) →
      ∀ (U' : ℕ) (cls' : List (ℕ × ℕ)), grow m c v Q U cls = some (U', cls') →
      (∀ i, U'.testBit i = true ↔ U0.testBit i = true ∧ i ∉ cls'.map Prod.fst) ∧
      (∀ p ∈ cls', p.2 = c) ∧ (∀ p ∈ cls', U0.testBit p.1 = true) ∧ Colors m cls' := by
  intro v
  induction v with
  | zero =>
      intro Q U U0 cls QU rel GI hall hin colors range U' cls' ok
      rw [grow] at ok
      split at ok
      · simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨rel, hall, hin, colors⟩
      · simp at ok
  | succ v ih =>
      intro Q U U0 cls QU rel GI hall hin colors range U' cls' ok
      rw [grow] at ok
      by_cases hQ : Q = 0
      · rw [ite_eq_left hQ] at ok
        simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨rel, hall, hin, colors⟩
      · rw [ite_eq_right hQ] at ok
        have Qpos : 0 < Q := Nat.pos_of_ne_zero hQ
        have Qv : Q.testBit (topBit Q 11 0 1024) = true :=
          topBit_testBit Q 11 0 1024 (by omega) (lt_two_pow_of_range (by decide) range)
            (by norm_num)
        generalize htop : topBit Q 11 0 1024 = w at ok Qv
        have Uv : U.testBit w = true := QU _ Qv
        have U0v : U0.testBit w = true := ((rel _).mp Uv).1
        have fresh : w ∉ cls.map Prod.fst := ((rel _).mp Uv).2
        have notadj : ∀ p ∈ cls, ¬ Adj m w p.1 := by
          intro p hp adj
          have h := GI _ Qv p hp
          obtain ⟨_, h2⟩ := adj
          rw [h] at h2
          exact Bool.noConfusion h2
        have Q' (i : ℕ) : (clear (Q ^^^ 2^w) (m w)).testBit i =
            ((if i = w then false else Q.testBit i) && !(m w).testBit i) := by
          rw [testBit_clear, testBit_xor_two_pow Qv]
        have Qbit : ∀ i, (clear (Q ^^^ 2^w) (m w)).testBit i = true →
            Q.testBit i = true := by
          intro i hi
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          by_cases hv : i = w
          · subst hv
            simp at hi0
          · simpa [hv] using hi0.1
        have QU' : ∀ i, (clear (Q ^^^ 2^w) (m w)).testBit i = true →
            (U ^^^ 2^w).testBit i = true := by
          intro i hi
          have hQ' := Qbit i hi
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          have hv : i ≠ w := by
            intro e
            subst e
            simp at hi0
          rw [testBit_xor_two_pow Uv, ite_eq_right hv]
          exact QU i hQ'
        have range' : ∀ i, (clear (Q ^^^ 2^w) (m w)).testBit i = true → i < 1024 :=
          fun i hi => range i (Qbit i hi)
        have rel' : ∀ i, (U ^^^ 2^w).testBit i = true ↔
            U0.testBit i = true ∧ i ∉ ((w, c) :: cls).map Prod.fst := by
          intro i
          rw [testBit_xor_two_pow Uv]
          constructor
          · intro hi
            have hi0 := hi
            by_cases hv : i = w
            · subst hv
              simp at hi0
            · have hi' : U.testBit i = true := by simpa [hv] using hi0
              obtain ⟨h1, h2⟩ := (rel i).mp hi'
              simp only [List.map_cons, List.mem_cons]
              exact ⟨h1, fun hm => hm.elim hv h2⟩
          · rintro ⟨h1, hm⟩
            simp only [List.map_cons, List.mem_cons] at hm
            have hv : i ≠ w := fun e => hm (Or.inl e)
            have h2 : i ∉ cls.map Prod.fst := fun h => hm (Or.inr h)
            have hi' := (rel i).mpr ⟨h1, h2⟩
            simp only [ite_eq_right hv]
            exact hi'
        have GI' : ∀ i, (clear (Q ^^^ 2^w) (m w)).testBit i = true →
            ∀ p ∈ (w, c) :: cls, (m p.1).testBit i = false := by
          intro i hi p hp
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            simpa using hi0.2
          · exact GI i (Qbit i hi) p hp'
        have hall' : ∀ p ∈ (w, c) :: cls, p.2 = c := by
          intro p hp
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            rfl
          · exact hall p hp'
        have hin' : ∀ p ∈ (w, c) :: cls, U0.testBit p.1 = true := by
          intro p hp
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            exact U0v
          · exact hin p hp'
        have colors' : Colors m ((w, c) :: cls) :=
          ⟨hc, fun p hp => le_of_eq (hall p hp), fun p hp _ => notadj p hp, fresh, colors⟩
        exact ih _ _ _ _ QU' rel' GI' hall' hin' colors' range' U' cls' ok

theorem sort_spec (m : ℕ → ℕ) :
    ∀ (fuel c U U0 : ℕ) (acc : List (ℕ × ℕ)),
      (∀ p ∈ acc, 1 ≤ p.2 ∧ p.2 ≤ c) →
      (∀ i, U.testBit i = true ↔ U0.testBit i = true ∧ i ∉ acc.map Prod.fst) →
      (∀ p ∈ acc, U0.testBit p.1 = true) →
      Colors m acc → (∀ i, U.testBit i = true → i < 1024) →
      ∀ order, sort m fuel c U acc = some order →
      Colors m order ∧ (∀ p ∈ order, U0.testBit p.1 = true) ∧
      (∀ i, i ∈ order.map Prod.fst ↔ U0.testBit i = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ ok
      rw [sort] at ok
      simp at ok
  | succ fuel ih =>
      intro c U U0 acc acc1 rel accIn colors range order ok
      rw [sort] at ok
      by_cases hU : U = 0
      · rw [ite_eq_left hU] at ok
        simp only [Option.some.injEq] at ok
        subst ok
        refine ⟨colors, accIn, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
          exact accIn p hp
        · by_contra hi'
          have h := (rel i).mpr ⟨hi, hi'⟩
          rw [hU, Nat.zero_testBit] at h
          exact Bool.noConfusion h
      · rw [ite_eq_right hU] at ok
        split at ok
        · rename_i U' cls hgrow
          obtain ⟨rel', hall, hin, colors'⟩ :=
            grow_spec m (c+1) (Nat.succ_pos c) (fuel+1) U U U [] (fun _ h => h)
              (fun i => ⟨fun h => ⟨h, fun hm => (List.not_mem_nil hm).elim⟩,
                fun ⟨h, _⟩ => h⟩)
              (fun i _ p hp => (List.not_mem_nil hp).elim)
              (fun p hp => (List.not_mem_nil hp).elim)
              (fun p hp => (List.not_mem_nil hp).elim) trivial range U' cls hgrow
          have acc1' : ∀ p ∈ cls ++ acc, 1 ≤ p.2 ∧ p.2 ≤ c+1 := by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · rw [hall p hp]
              exact ⟨Nat.succ_pos c, Nat.le_refl _⟩
            · obtain ⟨h1, h2⟩ := acc1 p hp
              exact ⟨h1, by omega⟩
          have rel'' : ∀ i, U'.testBit i = true ↔ U0.testBit i = true ∧ i ∉ (cls ++ acc).map Prod.fst := by
            intro i
            constructor
            · intro hi
              obtain ⟨h1, h2⟩ := (rel' i).mp hi
              obtain ⟨h3, h4⟩ := (rel i).mp h1
              refine ⟨h3, fun hm => ?_⟩
              obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hm
              rcases List.mem_append.mp hq with hq | hq
              · refine h2 ?_
                rw [← hqi]
                exact List.mem_map.mpr ⟨q, hq, rfl⟩
              · refine h4 ?_
                rw [← hqi]
                exact List.mem_map.mpr ⟨q, hq, rfl⟩
            · rintro ⟨h1, hm⟩
              have h2 : i ∉ cls.map Prod.fst := fun hc => by
                obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hc
                exact hm (List.mem_map.mpr ⟨q, List.mem_append.mpr (Or.inl hq), hqi⟩)
              have h4 : i ∉ acc.map Prod.fst := fun hc => by
                obtain ⟨q, hq, hqi⟩ := List.mem_map.mp hc
                exact hm (List.mem_map.mpr ⟨q, List.mem_append.mpr (Or.inr hq), hqi⟩)
              exact (rel' i).mpr ⟨(rel i).mpr ⟨h1, h4⟩, h2⟩
          have accIn' : ∀ p ∈ cls ++ acc, U0.testBit p.1 = true := by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact ((rel p.1).mp (hin p hp)).1
            · exact accIn p hp
          have dis : ∀ v ∈ cls.map Prod.fst, v ∉ acc.map Prod.fst := by
            intro v hv
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
            exact ((rel p.1).mp (hin p hp)).2
          have lt : ∀ q ∈ cls, ∀ p ∈ acc, p.2 < q.2 := by
            intro q hq p hp
            rw [hall q hq]
            exact Nat.lt_succ_of_le (acc1 p hp).2
          have range' : ∀ i, U'.testBit i = true → i < 1024 := by
            intro i hi
            exact range i ((rel' i).mp hi).1
          exact ih (c+1) U' U0 (cls ++ acc) acc1' rel'' accIn'
            (Colors.append_classes colors' colors lt dis) range' order ok
        · simp at ok

set_option exponentiation.threshold 4096 in
theorem noClique_sound (m : ℕ → ℕ) : ∀ (k avail : ℕ), noClique m k avail = true →
    ∀ C : Finset ℕ, (∀ i ∈ C, avail.testBit i = true) → Clique m C → C.card < k
  | 0, _, ok, _, _, _ => by simp [noClique] at ok
  | k+1, avail, ok, C, sub, cli => by
      rw [noClique] at ok
      by_cases hlt : avail < 2^1024
      · rw [ite_eq_left hlt] at ok
        have range : ∀ i, avail.testBit i = true → i < 1024 := by
          intro i hi
          by_contra h
          have top : avail < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow top] at hi
          exact Bool.noConfusion hi
        by_cases az : avail = 0
        · rw [ite_eq_left az] at ok
          have e : C = ∅ :=
            Finset.ext fun i => ⟨fun hi => by
              have h := sub i hi
              rw [az, Nat.zero_testBit] at h
              exact Bool.noConfusion h,
              fun hi => (Finset.notMem_empty i hi).elim⟩
          subst e
          simp
        · rw [ite_eq_right az] at ok
          split at ok
          · rename_i order horder
            obtain ⟨colors, inU, cover⟩ := sort_spec m 1024 0 avail avail []
              (fun p hp => (List.not_mem_nil hp).elim)
              (fun i => ⟨fun h => ⟨h, fun hm => (List.not_mem_nil hm).elim⟩, fun ⟨h, _⟩ => h⟩)
              (fun p hp => (List.not_mem_nil hp).elim) trivial range order horder
            exact scan_sound (fun a ha => noClique_sound m k a ha) order avail colors inU ok C sub
              (fun i hi => (cover i).mpr (sub i hi)) cli
          · simp at ok
      · rw [ite_eq_right hlt] at ok
        simp at ok

/-! ### The masks as a list -/

/-- The disjointness masks of the members of `as` against the list `xs`,
in the order of `as`. -/
def maskList : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | xs, a :: as => disjointMask a xs :: maskList xs as

theorem maskList_getD : ∀ (xs as : List ℕ) (i : ℕ), i < as.length →
    (maskList xs as).getD i 0 = disjointMask (as.getD i 0) xs
  | _, [], i, h => absurd h (Nat.not_lt_zero i)
  | xs, a :: as, 0, _ => rfl
  | xs, a :: as, i+1, h => by
      simp only [maskList, List.getD_cons_succ]
      exact maskList_getD xs as i (Nat.lt_of_succ_lt_succ h)

/-- The mask of a position: its entry in the list below the length of
the signatures, and the defining expression above it. -/
def maskFun (xs : List ℕ) : ℕ → ℕ :=
  fun v => if v < xs.length then (maskList xs xs).getD v 0 else masksOf xs v

theorem maskFun_eq (xs : List ℕ) : maskFun xs = masksOf xs := by
  funext v
  by_cases h : v < xs.length
  · simp only [maskFun, ite_eq_left h, masksOf, maskList_getD xs xs v h]
  · simp only [maskFun, ite_eq_right h]

/-- The search on an explicit list of signatures: no zero, and no
clique of `d` pairwise disjoint positions. -/
def listCheck (d : ℕ) (xs : List ℕ) : Bool :=
  (xs.all fun x => x != 0) && noClique (maskFun xs) d (2^xs.length - 1)

/-- The list-backed colour-bounded spoke check. -/
def spokeCheck'' (k d : ℕ) (g : List ℕ) : Bool := listCheck d (spokeSignatures k g)

/-- A certificate of the list-backed search is a certificate of the spoke
test. The argument is that of `Color102.spokeCheck_of_color`. -/
theorem spokeCheck_of_list {k d : ℕ} {g : List ℕ} (ok : spokeCheck'' k d g = true) :
    spokeCheck k d g = true := by
  simp only [spokeCheck'', listCheck, maskFun_eq, Bool.and_eq_true_iff] at ok
  obtain ⟨nz, okn⟩ := ok
  have noPack : ∀ D : Finset ℕ, (∀ v ∈ D, v ∈ spokeSignatures k g) → D.card = d →
      (∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) → False := by
    intro D hD hcard apart
    have mem' : ∀ v ∈ D, ∃ p : ℕ, p < (spokeSignatures k g).length ∧
        (spokeSignatures k g).getD p 0 = v := by
      intro v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hD v hv)
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
      refine ⟨i, h1, ?_⟩
      rw [List.getElem_eq_getD (h := h1) 0] at h2
      exact h2
    choose! pos hpos using mem'
    have inj : Set.InjOn pos ↑D := by
      intro v hv w hw e
      have hv' : v ∈ D := Finset.mem_coe.mp hv
      have hw' : w ∈ D := Finset.mem_coe.mp hw
      by_contra ne
      have h1 := (hpos v hv').2
      have h2 := (hpos w hw').2
      rw [e] at h1
      exact ne (h1.symm.trans h2)
    have sub : ∀ i ∈ D.image pos, (2^(spokeSignatures k g).length - 1).testBit i = true := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      simp only [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ((hpos v (Finset.mem_coe.mp hv)).1)
    have cli : Clique (masksOf (spokeSignatures k g)) (D.image pos) := by
      intro i hi j hj ne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
      have hv' : v ∈ D := Finset.mem_coe.mp hv
      have hw' : w ∈ D := Finset.mem_coe.mp hw
      have hvw : v ≠ w := fun e => ne (by rw [e])
      have ap : v &&& w = 0 := apart v hv' w hw' hvw
      refine ⟨?_, ?_⟩
      · show ((masksOf (spokeSignatures k g)) (pos v)).testBit (pos w) = true
        rw [masksOf, testBit_disjointMask _ _ _ (hpos w hw').1, (hpos v hv').2, (hpos w hw').2,
          Nat.land_comm w v, ap]
        rfl
      · show ((masksOf (spokeSignatures k g)) (pos w)).testBit (pos v) = true
        rw [masksOf, testBit_disjointMask _ _ _ (hpos v hv').1, (hpos v hv').2, (hpos w hw').2, ap]
        rfl
    have bound := noClique_sound _ d _ okn _ sub cli
    rw [Finset.card_image_of_injOn inj, hcard] at bound
    exact (Nat.lt_irrefl d bound).elim
  simp only [spokeCheck, nz, excludes_of_noPack d _ nz noPack, Bool.and_true]

/-- The form a generated page uses. The rows, the signatures and the
masks of a table are each decided in a declaration of their own, so that
no kernel reduction of a table of several hundred maximal rows exceeds
the memory of the lane. -/
theorem spokeCheck_of_lists {k d : ℕ} {g : List ℕ} {xs : List ℕ}
    (sig : spokeSignatures k g = xs) (check : listCheck d xs = true) :
    spokeCheck k d g = true := by
  refine spokeCheck_of_list (k := k) (d := d) (g := g) ?_
  show listCheck d (spokeSignatures k g) = true
  rw [sig]
  exact check

end Erdos151.ActiveCuts.RowMasks.Color103
