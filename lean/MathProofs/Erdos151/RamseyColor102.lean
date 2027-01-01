import MathProofs.Erdos151.RamseySpokeBound
import Mathlib.Data.Nat.Bitwise

/-! A colour-bounded search for the spoke test. `excludes` scans every
tail and filters it once for each of its members. On the 25/67 tables the
scan of one certificate visits hundreds of thousands to millions of lists.
Here the signatures are the vertices of a graph in which two positions are
adjacent when their masks contain each other. A greedy colouring divides
the candidates into classes without adjacent pairs, so a clique needs one
vertex per class. The search takes one vertex at a time, follows its
neighbours, and ends a branch as soon as the remaining classes are too few
for a clique. Every set is a bit mask. Fuel only produces `none`; a run
that runs out of fuel certifies nothing. A certificate of the search
implies `spokeCheck`, so `Guard100.copy` consumes it unchanged. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.Color102

/-- Adjacency of two positions: each mask contains the other position. -/
def Adj (m : ℕ → ℕ) (i j : ℕ) : Prop := (m i).testBit j = true ∧ (m j).testBit i = true

theorem Adj.symm {m : ℕ → ℕ} {i j : ℕ} (h : Adj m i j) : Adj m j i := ⟨h.2, h.1⟩

/-- A clique inside a mask: pairwise adjacent positions. -/
def Clique (m : ℕ → ℕ) (C : Finset ℕ) : Prop := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Adj m i j

theorem Clique.subset {m : ℕ → ℕ} {C D : Finset ℕ} (h : Clique m C) (s : D ⊆ C) : Clique m D :=
  fun i hi j hj ne => h i (s hi) j (s hj) ne

/-- Remove the bits of `y` from `x`. -/
def clear (x y : ℕ) : ℕ := x ^^^ (x &&& y)

theorem testBit_clear (x y i : ℕ) : (clear x y).testBit i = (x.testBit i && !y.testBit i) := by
  unfold clear
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem testBit_xor_two_pow {x v i : ℕ} (h : x.testBit v = true) :
    (x ^^^ 2^v).testBit i = if i = v then false else x.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hv : i = v
  · subst hv
    simp [h]
  · have hv' : ¬ (v = i) := fun e => hv e.symm
    rw [decide_eq_false hv', ite_eq_right hv]
    cases x.testBit i <;> rfl

/-- One colour class. Take the highest remaining candidate, record it, and
drop it and its neighbours from the candidates. `Q` holds the candidates,
`U` the uncoloured positions and `acc` the members of the class. -/
def grow (m : ℕ → ℕ) (c : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, Q, U, acc => if Q = 0 then some (U, acc) else none
  | fuel+1, Q, U, acc =>
      if Q = 0 then some (U, acc)
      else grow m c fuel (clear (Q ^^^ 2^Nat.log2 Q) (m (Nat.log2 Q)))
        (U ^^^ 2^Nat.log2 Q) ((Nat.log2 Q, c) :: acc)

/-- The colour classes in increasing order of colour. The result begins
with the highest colour; `U` is the set of uncoloured positions. -/
def sort (m : ℕ → ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, _, _ => none
  | fuel+1, c, U, acc =>
      if U = 0 then some acc
      else match grow m (c+1) (fuel+1) U U [] with
        | some (U', cls) => sort m fuel (c+1) U' (cls ++ acc)
        | none => none

/-- Follow the colour-sorted list from its head. A clique among the
remaining vertices needs one vertex of each remaining class. -/
def scan (m : ℕ → ℕ) (f : ℕ → Bool) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | k, avail, (v, c) :: rest =>
      if k > c then true
      else scan m f k (avail ^^^ 2^v) rest && f ((avail ^^^ 2^v) &&& m v)

/-- No clique of size `k` inside the bits of `avail`. -/
def noClique (m : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, avail =>
      if avail = 0 then true
      else match sort m (Nat.log2 avail + 2) 0 avail [] with
        | some order => scan m (fun a => noClique m k a) (k+1) avail order
        | none => false

/-- The colour certificate of a list: positive colours that do not
increase, no repeated position, and no adjacent pair of one colour. -/
def Colors (m : ℕ → ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (v, c) :: rest =>
      1 ≤ c ∧ (∀ p ∈ rest, p.2 ≤ c) ∧ (∀ p ∈ rest, p.2 = c → ¬ Adj m v p.1) ∧
      (v ∉ rest.map Prod.fst) ∧ Colors m rest

theorem Colors.one {m : ℕ → ℕ} : ∀ {order : List (ℕ × ℕ)}, Colors m order → ∀ p ∈ order, 1 ≤ p.2
  | [], _, p, h => (List.not_mem_nil h).elim
  | (v, c) :: rest, h, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1
      · exact Colors.one h.2.2.2.2 p hp'

theorem Colors.same {m : ℕ → ℕ} : ∀ {order : List (ℕ × ℕ)}, Colors m order →
    ∀ {i c j}, (i, c) ∈ order → (j, c) ∈ order → i ≠ j → ¬ Adj m i j
  | [], _, i, c, j, hi, _, _, _ => (List.not_mem_nil hi).elim
  | (v, d) :: rest, h, i, c, j, hi, hj, ne, adj => by
      rcases List.mem_cons.mp hi with e | hi'
      · obtain ⟨hiv, hcd⟩ := Prod.mk.inj e
        rcases List.mem_cons.mp hj with e' | hj'
        · obtain ⟨hjv, _⟩ := Prod.mk.inj e'
          exact ne (hiv.trans hjv.symm)
        · subst hiv
          subst hcd
          exact h.2.2.1 ⟨j, _⟩ hj' rfl adj
      · rcases List.mem_cons.mp hj with e' | hj'
        · obtain ⟨hjv, hcd⟩ := Prod.mk.inj e'
          subst hjv
          subst hcd
          exact h.2.2.1 ⟨i, _⟩ hi' rfl adj.symm
        · exact Colors.same h.2.2.2.2 hi' hj' ne adj

theorem Colors.le_head {m : ℕ → ℕ} {v c : ℕ} {rest : List (ℕ × ℕ)} (h : Colors m ((v, c) :: rest)) :
    ∀ p ∈ (v, c) :: rest, 1 ≤ p.2 ∧ p.2 ≤ c := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨h.1, Nat.le_refl c⟩
  · exact ⟨Colors.one h.2.2.2.2 p hp', h.2.1 p hp'⟩

/-- Prepend classes of larger colours. -/
theorem Colors.append_classes {m : ℕ → ℕ} :
    ∀ {a b : List (ℕ × ℕ)}, Colors m a → Colors m b → (∀ q ∈ a, ∀ p ∈ b, p.2 < q.2) →
      (∀ v ∈ a.map Prod.fst, v ∉ b.map Prod.fst) → Colors m (a ++ b) := by
  intro a
  induction a with
  | nil => intro b _ hb _ _; exact hb
  | cons q a' ih =>
      obtain ⟨v, c⟩ := q
      intro b ha hb lt dis
      refine ⟨ha.1, ?_, ?_, ?_,
        ih ha.2.2.2.2 hb (fun q hq => lt q (List.mem_cons_of_mem _ hq)) ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ha.2.1 p hp
        · exact (lt (v, c) (List.mem_cons_self ..) p hp).le
      · intro p hp hc
        rcases List.mem_append.mp hp with hp | hp
        · exact ha.2.2.1 p hp hc
        · exact (Nat.lt_irrefl c (hc ▸ lt (v, c) (List.mem_cons_self ..) p hp)).elim
      · intro hv
        obtain ⟨u, hu, huv⟩ := List.mem_map.mp hv
        rcases List.mem_append.mp hu with hu | hu
        · exact ha.2.2.2.1 (List.mem_map.mpr ⟨u, hu, huv⟩)
        · exact dis _ (List.mem_map.mpr ⟨(v, c), List.mem_cons_self .., rfl⟩)
            (List.mem_map.mpr ⟨u, hu, huv⟩)
      · intro w hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
        exact dis _ (List.mem_map.mpr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)

theorem scan_sound {m : ℕ → ℕ} {k : ℕ} {f : ℕ → Bool}
    (hf : ∀ a, f a = true → ∀ C : Finset ℕ, (∀ i ∈ C, a.testBit i = true) → Clique m C →
      C.card < k) :
    ∀ (order : List (ℕ × ℕ)) (avail : ℕ), Colors m order → (∀ p ∈ order, avail.testBit p.1 = true) →
      scan m f (k+1) avail order = true →
      ∀ C : Finset ℕ, (∀ i ∈ C, avail.testBit i = true) → (∀ i ∈ C, i ∈ order.map Prod.fst) →
        Clique m C → C.card < k+1 := by
  intro order
  induction order with
  | nil =>
      intro avail _ _ _ C sub mem cli
      have e : C = ∅ :=
        Finset.ext fun i => ⟨fun hi => (List.not_mem_nil (mem i hi)).elim,
          fun hi => (Finset.notMem_empty i hi).elim⟩
      subst e
      simp
  | cons p rest ih =>
      obtain ⟨v, c⟩ := p
      intro avail h av ok C sub mem cli
      have avv : avail.testBit v = true := av (v, c) (List.mem_cons_self ..)
      have left (i : ℕ) (ne : i ≠ v) : (avail ^^^ 2^v).testBit i = avail.testBit i := by
        rw [testBit_xor_two_pow avv]
        simp [ne]
      rw [scan] at ok
      by_cases kc : k+1 > c
      · rw [ite_eq_left kc] at ok
        have mem' : ∀ i ∈ C, ∃ c', (i, c') ∈ (v, c) :: rest := by
          intro i hi
          obtain ⟨q, hq, hqi⟩ := List.mem_map.mp (mem i hi)
          obtain ⟨a, b⟩ := q
          subst hqi
          exact ⟨b, hq⟩
        choose! col hcol using mem'
        have inj : Set.InjOn (fun i => col i - 1) ↑C := by
          intro i hi j hj e
          have hi' : i ∈ C := Finset.mem_coe.mp hi
          have hj' : j ∈ C := Finset.mem_coe.mp hj
          have e' : col i - 1 = col j - 1 := e
          by_contra ne
          have h1 := (Colors.le_head h _ (hcol i hi')).1
          have h2 := (Colors.le_head h _ (hcol j hj')).1
          have e'' : col i = col j := by omega
          have hjc : (j, col i) ∈ (v, c) :: rest := by
            rw [e'']
            exact hcol j hj'
          exact Colors.same h (hcol i hi') hjc ne (cli i hi' j hj' ne)
        have range : C.image (fun i => col i - 1) ⊆ Finset.range c := by
          apply Finset.image_subset_iff.mpr
          intro i hi
          obtain ⟨h1, h2⟩ := Colors.le_head h _ (hcol i (Finset.mem_coe.mp hi))
          exact Finset.mem_range.mpr (by omega)
        have le : C.card ≤ c := by
          have h1 : C.card = (C.image (fun i => col i - 1)).card := (Finset.card_image_of_injOn inj).symm
          have h2 := Finset.card_le_card range
          rw [Finset.card_range] at h2
          omega
        omega
      · rw [ite_eq_right kc] at ok
        obtain ⟨ok1, ok2⟩ := Bool.and_eq_true_iff.mp ok
        by_cases vc : v ∈ C
        · have er : ∀ w ∈ C.erase v, ((avail ^^^ 2^v) &&& m v).testBit w = true := by
            intro w hw
            obtain ⟨ne, hw'⟩ := Finset.mem_erase.mp hw
            have h2 : (m v).testBit w = true := (cli w hw' v vc ne).2
            rw [Nat.testBit_and, left w ne, sub w hw', h2]
            rfl
          have bound := hf _ ok2 (C.erase v) er (cli.subset (erase_subset v C))
          have pos : 0 < C.card := Finset.card_pos.mpr ⟨v, vc⟩
          rw [Finset.card_erase_of_mem vc] at bound
          omega
        · have sub' : ∀ i ∈ C, (avail ^^^ 2^v).testBit i = true := by
            intro i hi
            have hv : i ≠ v := by
              intro e
              subst e
              exact vc hi
            rw [left i hv]
            exact sub i hi
          have mem' : ∀ i ∈ C, i ∈ rest.map Prod.fst := by
            intro i hi
            have hm := mem i hi
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with e | h'
            · subst e
              exact (vc hi).elim
            · exact h'
          have av' : ∀ p ∈ rest, (avail ^^^ 2^v).testBit p.1 = true := by
            intro p hp
            have hv : p.1 ≠ v := fun e => h.2.2.2.1 (by
              rw [← e]
              exact List.mem_map.mpr ⟨p, hp, rfl⟩)
            rw [left p.1 hv]
            exact av p (List.mem_cons_of_mem _ hp)
          exact ih (avail ^^^ 2^v) h.2.2.2.2 av' ok1 C sub' mem' cli

theorem grow_spec (m : ℕ → ℕ) (c : ℕ) (hc : 1 ≤ c) :
    ∀ (fuel Q U U0 : ℕ) (cls : List (ℕ × ℕ)),
      (∀ i, Q.testBit i = true → U.testBit i = true) →
      (∀ i, U.testBit i = true ↔ U0.testBit i = true ∧ i ∉ cls.map Prod.fst) →
      (∀ i, Q.testBit i = true → ∀ p ∈ cls, (m p.1).testBit i = false) →
      (∀ p ∈ cls, p.2 = c) → (∀ p ∈ cls, U0.testBit p.1 = true) →
      Colors m cls →
      ∀ (U' : ℕ) (cls' : List (ℕ × ℕ)), grow m c fuel Q U cls = some (U', cls') →
      (∀ i, U'.testBit i = true ↔ U0.testBit i = true ∧ i ∉ cls'.map Prod.fst) ∧
      (∀ p ∈ cls', p.2 = c) ∧ (∀ p ∈ cls', U0.testBit p.1 = true) ∧ Colors m cls' := by
  intro fuel
  induction fuel with
  | zero =>
      intro Q U U0 cls QU rel GI hall hin colors U' cls' ok
      rw [grow] at ok
      split at ok
      · simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨rel, hall, hin, colors⟩
      · simp at ok
  | succ fuel ih =>
      intro Q U U0 cls QU rel GI hall hin colors U' cls' ok
      rw [grow] at ok
      by_cases hQ : Q = 0
      · rw [ite_eq_left hQ] at ok
        simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨rel, hall, hin, colors⟩
      · rw [ite_eq_right hQ] at ok
        have Qv : Q.testBit (Nat.log2 Q) = true := Nat.testBit_log2 hQ
        have Uv : U.testBit (Nat.log2 Q) = true := QU _ Qv
        have U0v : U0.testBit (Nat.log2 Q) = true := ((rel _).mp Uv).1
        have fresh : Nat.log2 Q ∉ cls.map Prod.fst := ((rel _).mp Uv).2
        have notadj : ∀ p ∈ cls, ¬ Adj m (Nat.log2 Q) p.1 := by
          intro p hp adj
          have h := GI _ Qv p hp
          obtain ⟨_, h2⟩ := adj
          rw [h] at h2
          exact Bool.noConfusion h2
        have Q' (i : ℕ) : (clear (Q ^^^ 2^Nat.log2 Q) (m (Nat.log2 Q))).testBit i =
            ((if i = Nat.log2 Q then false else Q.testBit i) && !(m (Nat.log2 Q)).testBit i) := by
          rw [testBit_clear, testBit_xor_two_pow Qv]
        have Qbit : ∀ i, (clear (Q ^^^ 2^Nat.log2 Q) (m (Nat.log2 Q))).testBit i = true →
            Q.testBit i = true := by
          intro i hi
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          by_cases hv : i = Nat.log2 Q
          · subst hv
            simp at hi0
          · simpa [hv] using hi0.1
        have QU' : ∀ i, (clear (Q ^^^ 2^Nat.log2 Q) (m (Nat.log2 Q))).testBit i = true →
            (U ^^^ 2^Nat.log2 Q).testBit i = true := by
          intro i hi
          have hQ' := Qbit i hi
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          have hv : i ≠ Nat.log2 Q := by
            intro e
            subst e
            simp at hi0
          rw [testBit_xor_two_pow Uv, ite_eq_right hv]
          exact QU i hQ'
        have rel' : ∀ i, (U ^^^ 2^Nat.log2 Q).testBit i = true ↔
            U0.testBit i = true ∧ i ∉ ((Nat.log2 Q, c) :: cls).map Prod.fst := by
          intro i
          rw [testBit_xor_two_pow Uv]
          constructor
          · intro hi
            have hi0 := hi
            by_cases hv : i = Nat.log2 Q
            · subst hv
              simp at hi0
            · have hi' : U.testBit i = true := by simpa [hv] using hi0
              obtain ⟨h1, h2⟩ := (rel i).mp hi'
              simp only [List.map_cons, List.mem_cons]
              exact ⟨h1, fun hm => hm.elim hv h2⟩
          · rintro ⟨h1, hm⟩
            simp only [List.map_cons, List.mem_cons] at hm
            have hv : i ≠ Nat.log2 Q := fun e => hm (Or.inl e)
            have h2 : i ∉ cls.map Prod.fst := fun h => hm (Or.inr h)
            have hi' := (rel i).mpr ⟨h1, h2⟩
            simp only [ite_eq_right hv]
            exact hi'
        have GI' : ∀ i, (clear (Q ^^^ 2^Nat.log2 Q) (m (Nat.log2 Q))).testBit i = true →
            ∀ p ∈ (Nat.log2 Q, c) :: cls, (m p.1).testBit i = false := by
          intro i hi p hp
          have hi0 := hi
          rw [Q' i, Bool.and_eq_true_iff] at hi0
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            simpa using hi0.2
          · exact GI i (Qbit i hi) p hp'
        have hall' : ∀ p ∈ (Nat.log2 Q, c) :: cls, p.2 = c := by
          intro p hp
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            rfl
          · exact hall p hp'
        have hin' : ∀ p ∈ (Nat.log2 Q, c) :: cls, U0.testBit p.1 = true := by
          intro p hp
          rcases List.mem_cons.mp hp with e | hp'
          · subst e
            exact U0v
          · exact hin p hp'
        have colors' : Colors m ((Nat.log2 Q, c) :: cls) :=
          ⟨hc, fun p hp => le_of_eq (hall p hp), fun p hp _ => notadj p hp, fresh, colors⟩
        exact ih _ _ _ _ QU' rel' GI' hall' hin' colors' U' cls' ok

theorem sort_spec (m : ℕ → ℕ) :
    ∀ (fuel c U U0 : ℕ) (acc : List (ℕ × ℕ)),
      (∀ p ∈ acc, 1 ≤ p.2 ∧ p.2 ≤ c) →
      (∀ i, U.testBit i = true ↔ U0.testBit i = true ∧ i ∉ acc.map Prod.fst) →
      (∀ p ∈ acc, U0.testBit p.1 = true) →
      Colors m acc →
      ∀ order, sort m fuel c U acc = some order →
      Colors m order ∧ (∀ p ∈ order, U0.testBit p.1 = true) ∧
      (∀ i, i ∈ order.map Prod.fst ↔ U0.testBit i = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ ok
      rw [sort] at ok
      simp at ok
  | succ fuel ih =>
      intro c U U0 acc acc1 rel accIn colors order ok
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
              (fun p hp => (List.not_mem_nil hp).elim) trivial U' cls hgrow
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
          exact ih (c+1) U' U0 (cls ++ acc) acc1' rel'' accIn'
            (Colors.append_classes colors' colors lt dis) order ok
        · simp at ok

theorem noClique_sound (m : ℕ → ℕ) : ∀ (k avail : ℕ), noClique m k avail = true →
    ∀ C : Finset ℕ, (∀ i ∈ C, avail.testBit i = true) → Clique m C → C.card < k
  | 0, _, ok, _, _, _ => by simp [noClique] at ok
  | k+1, avail, ok, C, sub, cli => by
      rw [noClique] at ok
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
          obtain ⟨colors, inU, cover⟩ := sort_spec m (Nat.log2 avail + 2) 0 avail avail []
            (fun p hp => (List.not_mem_nil hp).elim)
            (fun i => ⟨fun h => ⟨h, fun hm => (List.not_mem_nil hm).elim⟩, fun ⟨h, _⟩ => h⟩)
            (fun p hp => (List.not_mem_nil hp).elim) trivial order horder
          exact scan_sound (fun a ha => noClique_sound m k a ha) order avail colors inU ok C sub
            (fun i hi => (cover i).mpr (sub i hi)) cli
        · simp at ok

/-- The disjointness mask of a signature against a list, in list order. -/
def disjointMask (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (disjointMask a ys <<< 1) ||| (if y &&& a = 0 then 1 else 0)

theorem testBit_disjointMask (a : ℕ) :
    ∀ (xs : List ℕ) (i : ℕ), i < xs.length →
      (disjointMask a xs).testBit i = decide ((xs.getD i 0) &&& a = 0)
  | [], i, h => (Nat.not_lt_zero i h).elim
  | y :: ys, 0, _ => by
      rw [disjointMask, Nat.testBit_or, List.getD_cons_zero]
      have h0 : ((disjointMask a ys <<< 1).testBit 0) = false := by
        rw [Nat.testBit_shiftLeft]
        simp
      rw [h0, Bool.false_or]
      by_cases hb : y &&& a = 0
      · rw [ite_eq_left hb, Nat.testBit_one_zero, decide_eq_true hb]
      · rw [ite_eq_right hb, Nat.zero_testBit, decide_eq_false hb]
  | y :: ys, i+1, h => by
      rw [disjointMask, Nat.testBit_or, List.getD_cons_succ]
      have h1 : ((disjointMask a ys <<< 1).testBit (i+1)) = (disjointMask a ys).testBit i := by
        rw [Nat.testBit_shiftLeft]
        simp
      rw [h1, testBit_disjointMask a ys i (Nat.lt_of_succ_lt_succ h)]
      have h2 : ((1 : ℕ).testBit (i+1)) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow' i),
          Nat.and_zero]
        rfl
      by_cases hb : y &&& a = 0
      · rw [ite_eq_left hb, h2, Bool.or_false]
      · rw [ite_eq_right hb, Nat.zero_testBit, Bool.or_false]

/-- The masks of a list of signatures: position `j` lies in the mask of `i`
when the two signatures are disjoint. -/
def masksOf (xs : List ℕ) : ℕ → ℕ := fun i => disjointMask (xs.getD i 0) xs

/-- The colour-bounded spoke check. -/
def spokeCheck' (k d : ℕ) (g : List ℕ) : Bool :=
  ((spokeSignatures k g).all fun x => x != 0) &&
    noClique (masksOf (spokeSignatures k g)) d (2^(spokeSignatures k g).length - 1)

/-- Every pack of `d` pairwise disjoint signatures would make `excludes`
fail. The list has no zero. -/
theorem excludes_of_noPack : ∀ (d : ℕ) (xs : List ℕ), xs.all (fun x => x != 0) = true →
    (∀ D : Finset ℕ, (∀ v ∈ D, v ∈ xs) → D.card = d →
      (∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) → False) →
    excludes d xs = true := by
  intro d
  induction d with
  | zero =>
      intro xs _ H
      refine absurd (H ∅ (fun v hv => absurd hv (Finset.notMem_empty v)) Finset.card_empty
        (fun v hv _ _ _ => absurd hv (Finset.notMem_empty v))) ?_
      simp
  | succ d ih =>
      intro xs nz H
      have key : ∀ (r : List ℕ), (∀ v, v ∈ r → v ∈ xs) →
          everyTail (fun x ys => excludes d (List.filter (fun y => x &&& y == 0) ys)) r = true := by
        intro r
        induction r with
        | nil => intro _; rfl
        | cons x r ihr =>
            intro hr
            have hx : x ∈ xs := hr x (List.mem_cons_self ..)
            have hx0 : (x != 0) = true := List.all_eq_true.mp nz x hx
            have hxne : x ≠ 0 := by simpa using hx0
            have nzr : r.all (fun x => x != 0) = true :=
              List.all_eq_true.mpr fun y hy => List.all_eq_true.mp nz y (hr y (List.mem_cons_of_mem _ hy))
            have nzy : (List.filter (fun y => x &&& y == 0) r).all (fun x => x != 0) = true :=
              List.all_eq_true.mpr fun y hy => List.all_eq_true.mp nzr y (List.mem_filter.mp hy).1
            have Hy : ∀ D : Finset ℕ, (∀ v ∈ D, v ∈ List.filter (fun y => x &&& y == 0) r) →
                D.card = d → (∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) → False := by
              intro D hD hcard apart
              have hxD : x ∉ D := by
                intro hx'
                have hy := List.mem_filter.mp (hD x hx')
                have hzero : x = 0 := by simpa [Nat.and_self] using hy.2
                exact hxne hzero
              refine H (insert x D) ?_ ?_ ?_
              · intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact hx
                · exact hr v (List.mem_cons_of_mem _ (List.mem_filter.mp (hD v hv')).1)
              · rw [Finset.card_insert_of_notMem hxD, hcard]
              · intro v hv w hw ne
                rcases Finset.mem_insert.mp hv with e | hv'
                · rcases Finset.mem_insert.mp hw with e' | hw'
                  · exact absurd (e.trans e'.symm) ne
                  · have h0 : x &&& w = 0 := by
                      simpa using (List.mem_filter.mp (hD w hw')).2
                    rw [e]
                    exact h0
                · rcases Finset.mem_insert.mp hw with e' | hw'
                  · have h0 : x &&& v = 0 := by
                      simpa using (List.mem_filter.mp (hD v hv')).2
                    rw [e']
                    exact (Nat.land_comm v x).trans h0
                  · exact apart v hv' w hw' ne
            simp only [everyTail, ih _ nzy Hy, ihr (fun v hv => hr v (List.mem_cons_of_mem _ hv)),
              Bool.and_true]
      rw [excludes]
      exact key xs fun _ hv => hv

/-- A certificate of the colour-bounded search is a certificate of the spoke test. -/
theorem spokeCheck_of_color {k d : ℕ} {g : List ℕ} (ok : spokeCheck' k d g = true) :
    spokeCheck k d g = true := by
  rw [spokeCheck'] at ok
  obtain ⟨nz, okn⟩ := Bool.and_eq_true_iff.mp ok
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

end Erdos151.ActiveCuts.RowMasks.Color102
