import MathProofs.PrescribedCDC.TailRows
import MathProofs.PrescribedCDC.TailLanes

/-!
# Soundness of the thin-join certificate

A passing chunk decides, slot by slot, that the product of its left operand
with a moved right operand is full, or has the points of a moved witness
whose bounds are at least as large. The windows reach every later thin row
whose size keeps the pair within 256 points, and the stem symmetry gives
the pairs in the other order. Together they prove `tailClosed`.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

/-! ## Lanes, bounds and liveness -/

theorem lane_index {f : ℕ} (hf : f < 120) (w : Point) :
    16 * (laneAt f).c0s.getD (index w / 16) 0 + (laneAt f).c1s.getD (index w % 16) 0 =
      index (rename (laneRename f).symm w) := by
  have hd : index w / 16 < 16 := by have := index_lt w; omega
  have hm : index w % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [laneAt_eq, lanes_c0 f hf _ hd, lanes_c1 f hf _ hm, index_rename]

theorem moveIndex_eq {f : ℕ} (hf : f < 120) (w : Point) :
    moveIndex (laneAt f) (index w) = index (rename (laneRename f).symm w) := by
  rw [← lane_index hf w]
  change Nat.add (Nat.mul 16 (nth 0 (index w / 16) (laneAt f).c0s)) (nth 0 (index w % 16) (laneAt f).c1s) = _
  rw [nth_eq, nth_eq]
  rfl

theorem lane_mus {f : ℕ} (hf : f < 120) (s : Mask) :
    (laneAt f).mus.getD (mask s) 0 = mask (s ∘ laneRename f) := by
  rw [laneAt_eq]
  exact lanes_mus hf s

theorem capBits_planes (x m : ℕ) : capBits x m = (x.testBit (3 * m)).toNat +
    2 * (x.testBit (3 * m + 1)).toNat + 4 * (x.testBit (3 * m + 2)).toNat := by
  unfold capBits
  have h1 : x / 2 ^ (3 * m + 1) = x / 2 ^ (3 * m) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have h2 : x / 2 ^ (3 * m + 2) = x / 2 ^ (3 * m) / 4 := by
    rw [pow_add, Nat.div_div_eq_div_mul]
    rfl
  rw [Nat.toNat_testBit, Nat.toNat_testBit, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, h1, h2]
  omega

theorem capBits_congr {x y m n : ℕ} (h : ∀ d < 3, x.testBit (3 * m + d) = y.testBit (3 * n + d)) :
    capBits x m = capBits y n := by
  rw [capBits_planes, capBits_planes, ← Nat.add_zero (3 * m), ← Nat.add_zero (3 * n),
    h 0 (by decide), h 1 (by decide), h 2 (by decide)]

set_option exponentiation.threshold 60000 in
theorem live_active {w : ℕ} (h : live w = true) : Packed.active.testBit w = true := by
  have hw : w < 53504 ∧ (w < 56 ∨ 256 ≤ w) := by
    unfold live at h
    rw [blt_eq', blt_eq', ble_eq'] at h
    by_cases h1 : w < 53504
    · refine ⟨h1, ?_⟩
      by_cases h2 : w < 56
      · exact .inl h2
      · rw [decide_eq_true h1, decide_eq_false h2] at h
        exact .inr (of_decide_eq_true h)
    · rw [decide_eq_false h1] at h
      exact absurd h (by simp)
  rw [Packed.active, Nat.testBit_xor, Packed.frame, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hw.1]
  rcases hw.2 with h2 | h2
  · rw [decide_eq_false (by omega : ¬ w ≥ 56)]
    rfl
  · rw [decide_eq_false (by omega : ¬ w - 56 < 200)]
    simp

theorem check_bounds {c : Chunk} (h : check c = true) :
    64 * c.b0 ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ 64 * (c.b0 + c.nb) ∧ c.b0 + c.nb ≤ 64 := by
  rw [check_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-! ## One slot -/

section Slot
variable (F : Facts) {c : Chunk} {p : ℕ} (hB : p / 7680 < c.nb) (h64 : c.b0 + c.nb ≤ 64)
  (hu : slotRight c.b0 p < thin.length) {b : Row}
  (hb : Packed.Field b (thin.getD (slotRight c.b0 p) 0))
include F hB h64 hu hb

/-- A grid entry of the window is membership of the fork input in the moved
right operand. -/
theorem window_mem (Y : Point) :
    ((Grid.map (win c.b0 c.nb) pointGrid).get (index Y)).testBit p =
      decide (map4 Rmap Y ∈ (b.act (laneRename (slotLane p))).points) := by
  rw [F.window_point hB h64 (index_lt Y)]
  rw [show stem (index Y) = index (map4 Rmap Y) by rw [index_rmap]; rfl,
    moveIndex_eq (slotLane_lt p), ← colAt_point (index_lt _),
    F.colAt_testBit (by have := index_lt (rename (laneRename (slotLane p)).symm (map4 Rmap Y)); omega) hu,
    point_bit hb]
  exact decide_eq_decide.mpr (mem_act _ _ _).symm

theorem products_mem {a : Row} (ha : Packed.Field a (thin.getD c.left 0)) (P : Point) :
    ((products c (field (thin.getD c.left 0))).get (index P)).testBit p = true ↔
      ∃ x ∈ a.points, c.pm.testBit (index x) = true ∧
        (map4 Rmap (P + map4 Lmap x) ∈ (b.act (laneRename (slotLane p))).points ∨
         map4 Rmap (twist P + map4 Lmap x) ∈ (b.act (laneRename (slotLane p))).points) := by
  have tw : index P ^^^ (index P >>> 4) = index (twist P) := (index_twist P).symm
  have sw (Q x : Point) : index Q ^^^ (16 * (index x % 16) + index x / 16) = index (Q + map4 Lmap x) := by
    rw [index_add, index_lmap]
  rw [products_testBit (index_lt P)]
  constructor
  · rintro ⟨i, hi, hk, hw⟩
    obtain ⟨x, rfl⟩ := index_onto hi
    rw [Nat.testBit_and, Bool.and_eq_true, point_bit ha, decide_eq_true_eq] at hk
    rw [tw, sw, sw, window_mem F hB h64 hu hb, window_mem F hB h64 hu hb,
      decide_eq_true_eq, decide_eq_true_eq] at hw
    exact ⟨x, hk.1, hk.2, hw⟩
  · rintro ⟨x, hx, hk, hw⟩
    refine ⟨index x, index_lt x, ?_, ?_⟩
    · rw [Nat.testBit_and, point_bit ha, decide_eq_true hx, hk]
      rfl
    · rw [tw, sw, sw, window_mem F hB h64 hu hb, window_mem F hB h64 hu hb,
        decide_eq_true_eq, decide_eq_true_eq]
      exact hw

theorem rightCap_eq (s : Mask) : rightCap c (mask s) p = b.cap (s ∘ laneRename (slotLane p)) := by
  have hm := Packed.mask_bound s
  have hL := F.lane_sized (slotLane_lt p)
  have hmu := lane_mus (slotLane_lt p) s
  have hmu' : mask (s ∘ laneRename (slotLane p)) < 32 := Packed.mask_bound _
  have plane (d : ℕ) (hd : d < 3) : (win c.b0 c.nb (capGrid.getD (3 * mask s + d) 0)).testBit p =
      (field (thin.getD (slotRight c.b0 p) 0) >>> 256).testBit (3 * mask (s ∘ laneRename (slotLane p)) + d) := by
    rw [F.window_cap hB h64 (by omega), show (3 * mask s + d) / 3 = mask s by omega,
      show (3 * mask s + d) % 3 = d by omega, hmu, ← colAt_cap,
      F.colAt_testBit (by omega) hu, Nat.testBit_shiftRight]
  rw [← cap_bits hb, capBits_planes]
  unfold rightCap planeVal
  rw [← Nat.add_zero (3 * mask s), plane 0 (by decide), plane 1 (by decide), plane 2 (by decide)]
  simp only [Nat.add_zero]

end Slot

theorem moved_cap (F : Facts) {r : Run} (hlane : r.lane < 120) {k : ℕ} (hk : k < r.ws.length)
    {d : Row} (fd : Packed.Field d (r.ws.getD k 0)) (s : Mask) :
    capBits (moved r >>> (352 * k + 256)) (mask s) = d.cap (s ∘ laneRename r.lane) := by
  have hm := Packed.mask_bound s
  have hm' : mask (s ∘ laneRename r.lane) < 32 := Packed.mask_bound _
  rw [← cap_bits fd]
  apply capBits_congr
  intro j hj
  unfold moved
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show 352 * k + 256 + (3 * mask s + j) = 352 * k + (256 + 3 * mask s + j) by omega,
    move_caps (F.lane_sized hlane) hk hm hj, lane_mus hlane s,
    pack_testBit _ hk (by omega)]
  congr 1
  omega

theorem moved_point (F : Facts) {r : Run} (hlane : r.lane < 120) {k : ℕ} (hk : k < r.ws.length)
    {d : Row} (fd : Packed.Field d (r.ws.getD k 0)) (P : Point) :
    (moved r).testBit (352 * k + index P) = decide (P ∈ (d.act (laneRename r.lane)).points) := by
  have hdiv : index P / 16 < 16 := by have := index_lt P; omega
  have hmod : index P % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold moved
  rw [show index P = 16 * (index P / 16) + index P % 16 from (Nat.div_add_mod _ _).symm,
    move_points (F.lane_sized hlane) hk hdiv hmod, ← Nat.div_add_mod (index P) 16,
    show (16 * (index P / 16) + index P % 16) / 16 = index P / 16 by omega,
    show (16 * (index P / 16) + index P % 16) % 16 = index P % 16 by omega,
    lane_index hlane, pack_testBit _ hk (by have := index_lt (rename (laneRename r.lane).symm P); omega),
    point_bit fd]
  exact decide_eq_decide.mpr (mem_act _ _ _).symm

/-- The product in a slot of a passing chunk is full or represented. -/
theorem Facts.slot_closed (F : Facts) {c : Chunk} (hc : check c = true) {p : ℕ}
    (hp : (rel c.b0 c.nb c.lo c.hi).testBit p = true) (hu : slotRight c.b0 p < thin.length)
    {a b : Row} (ha : Packed.Field a (thin.getD c.left 0))
    (hb : Packed.Field b (thin.getD (slotRight c.b0 p) 0)) :
    (a.join (b.act (laneRename (slotLane p)))).points = univ ∨
      Represents rows (a.join (b.act (laneRename (slotLane p)))) := by
  obtain ⟨-, -, hB, h64, hres⟩ := F.check_slot hc hp
  have mem := products_mem F hB h64 hu hb ha
  have sound (P : Point) (hP : ((products c (field (thin.getD c.left 0))).get (index P)).testBit p = true) :
      P ∈ (a.join (b.act (laneRename (slotLane p)))).points := by
    obtain ⟨x, hx, -, hw⟩ := (mem P).mp hP
    change P ∈ joinPoints a.points (b.act (laneRename (slotLane p))).points
    rw [mem_joinPoints]
    exact hw.elim (fun h => .inl ⟨x, hx, h⟩) (fun h => .inr ⟨x, hx, h⟩)
  rcases hres with full | ⟨hpm, r, -, hlane, k, hk, hlive, hJ, hcaps⟩
  · left
    exact eq_univ_iff_forall.mpr fun P => sound P (full _ (index_lt P))
  · right
    have every (x : Point) : c.pm.testBit (index x) = true := by
      rw [hpm, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (index_lt x)
    have exact (P : Point) (hP : P ∈ (a.join (b.act (laneRename (slotLane p)))).points) :
        ((products c (field (thin.getD c.left 0))).get (index P)).testBit p = true := by
      have hP' : P ∈ joinPoints a.points (b.act (laneRename (slotLane p))).points := hP
      rw [mem_joinPoints] at hP'
      apply (mem P).mpr
      rcases hP' with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
      · exact ⟨x, hx, every x, .inl h⟩
      · exact ⟨x, hx, every x, .inr h⟩
    obtain ⟨d, hd, fd⟩ := Packed.exists_field (live_active hlive)
    refine ⟨d, List.mem_cons_of_mem _ hd, laneRename r.lane, ?_, fun s => ?_⟩
    · ext P
      constructor
      · intro hP
        have h1 := exact P hP
        rw [hJ (index P) (index_lt P), moved_point F hlane hk fd] at h1
        exact of_decide_eq_true h1
      · intro hP
        apply sound P
        rw [hJ (index P) (index_lt P), moved_point F hlane hk fd]
        exact decide_eq_true hP
    · have h := hcaps (mask s) (Packed.mask_bound s)
      rw [cap_bits ha, show 31 - mask s = mask (opp s) by
          have := (by decide : ∀ t : Mask, mask (opp t) = 31 - mask t) s; omega,
        cap_bits ha, rightCap_eq F hB h64 hu hb, rightCap_eq F hB h64 hu hb,
        moved_cap F hlane hk fd] at h
      exact h

/-! ## Windows -/

theorem leftsFrom_get : ∀ {Ls : List Left} {t₀ : ℕ}, leftsFrom Ls t₀ = true →
    ∀ i (h : i < Ls.length), leftOk (t₀ + i) Ls[i] = true
  | [], _, _, _, h => absurd h (by simp)
  | L :: Ls, t₀, hL, i, h => by
    change Bool.rec (motive := fun _ => Bool) false (leftsFrom Ls (Nat.succ t₀)) (leftOk t₀ L) = true at hL
    cases hok : leftOk t₀ L
    · rw [hok] at hL
      exact absurd hL (by simp)
    · rw [hok] at hL
      cases i with
      | zero => simpa using hok
      | succ i =>
        have := leftsFrom_get hL i (by simpa using h)
        rw [show t₀ + (i + 1) = Nat.succ t₀ + i by omega]
        simpa using this

theorem sortedBy_step {g : ℕ → ℕ} : ∀ {n : ℕ}, sortedBy g n = true → ∀ i < n, g i ≤ g (i + 1)
  | 0, _, _, hi => absurd hi (by omega)
  | n + 1, h, i, hi => by
    change Bool.rec (motive := fun _ => Bool) false (sortedBy g n) (Nat.ble (g n) (g (n + 1))) = true at h
    cases hb : Nat.ble (g n) (g (n + 1))
    · rw [hb] at h
      exact absurd h (by simp)
    · rw [hb] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact sortedBy_step h i hi
      · exact Nat.le_of_ble_eq_true hb

theorem sorted_mono {g : ℕ → ℕ} {n : ℕ} (h : sortedBy g n = true) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : g i ≤ g j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · exact Nat.le_trans (ih (by omega) (by omega)) (sortedBy_step h j (by omega))
    · rw [Nat.le_antisymm hij hi]

theorem spans_testBit {u : ℕ} : ∀ {cs : List Chunk},
    (spans cs).testBit u = true → ∃ c ∈ cs, c.lo ≤ u ∧ u < c.hi
  | [], h => by simp [spans] at h
  | c :: cs, h => by
    change (Nat.lor (spans cs) (Nat.sub (Nat.pow 2 c.hi) (Nat.pow 2 c.lo))).testBit u = true at h
    rw [lor_eq, sub_eq', pow_eq', pow_eq', Nat.testBit_or, Bool.or_eq_true, range_testBit,
      decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨c', hc', h'⟩ := spans_testBit h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    · exact ⟨c, List.mem_cons_self .., h⟩

theorem allLeft_mem {t : ℕ} : ∀ {cs : List Chunk}, allLeft t cs = true → ∀ c ∈ cs, c.left = t
  | [], _, _, hc => absurd hc (by simp)
  | c :: cs, h, c', hc' => by
    change Bool.rec (motive := fun _ => Bool) false (allLeft t cs) (Nat.beq c.left t) = true at h
    cases hb : Nat.beq c.left t
    · rw [hb] at h
      exact absurd h (by simp)
    · rw [hb] at h
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact Nat.eq_of_beq_eq_true hb
      · exact allLeft_mem h c' hc'

theorem leftOk_parts {t : ℕ} {L : Left} (h : leftOk t L = true) :
    L.hi ≤ thin.length ∧ (L.hi = thin.length ∨ 256 < size t + size L.hi) ∧
      (∀ u, t ≤ u → u < L.hi → ∃ c ∈ L.chunks, c.lo ≤ u ∧ u < c.hi) ∧
      ∀ c ∈ L.chunks, c.left = t := by
  unfold leftOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [ble_eq', decide_eq_true_eq, len_eq] at h1
  rw [beq_eq', blt_eq', decide_eq_true_eq, decide_eq_true_eq, len_eq, add_eq'] at h2
  rw [beq_eq', decide_eq_true_eq, land_eq, sub_eq', pow_eq', pow_eq'] at h3
  refine ⟨h1, h2, fun u htu hu => spans_testBit ?_, allLeft_mem h4⟩
  have := congrArg (fun x => x.testBit u) h3
  simp only [Nat.testBit_and, range_testBit] at this
  rw [decide_eq_true (show t ≤ u ∧ u < L.hi from ⟨htu, hu⟩), Bool.true_and] at this
  exact this

/-! ## All pairs -/

theorem Facts.ordered (F : Facts) (W : windowsOk = true) (C : ∀ c ∈ chunks, check c = true)
    {t u : ℕ} (htu : t ≤ u) (hu : u < thin.length) {a b : Row}
    (ha : Packed.Field a (thin.getD t 0)) (hb : Packed.Field b (thin.getD u 0))
    (hcard : a.points.card + b.points.card ≤ 256) (e : Rename) :
    (a.join (b.act e)).points = univ ∨ Represents rows (a.join (b.act e)) := by
  unfold windowsOk at W
  simp only [Bool.and_eq_true] at W
  obtain ⟨⟨hlen, hlefts⟩, hsort⟩ := W
  rw [beq_eq', decide_eq_true_eq, len_eq, len_eq] at hlen
  have ht : t < lefts.length := by omega
  have hok := leftsFrom_get hlefts t ht
  rw [Nat.zero_add] at hok
  obtain ⟨hhi, hsize, hcover, hleft⟩ := leftOk_parts hok
  by_cases hin : u < lefts[t].hi
  · obtain ⟨c, hc, hlo, hhi'⟩ := hcover u htu hin
    have hcl : c.left = t := hleft c hc
    have hcheck : check c = true := C c (mem_flatten.mpr ⟨_, List.getElem_mem _, hc⟩)
    obtain ⟨b1, b2, b3, b4⟩ := check_bounds hcheck
    obtain ⟨f, hf, rfl⟩ := laneRename_onto e
    obtain ⟨p, hp⟩ : ∃ p, p = 7680 * (u / 64 - c.b0) + 64 * f + u % 64 := ⟨_, rfl⟩
    have hr : (rel c.b0 c.nb c.lo c.hi).testBit p = true := by
      rw [rel_testBit _ _ (by omega)]
      exact decide_eq_true (by omega)
    have hsr : slotRight c.b0 p = u := by
      unfold slotRight
      omega
    have hsl : slotLane p = f := by
      unfold slotLane
      omega
    have := F.slot_closed hcheck hr (by rw [hsr]; exact hu) (by rw [hcl]; exact ha)
      (by rw [hsr]; exact hb)
    rwa [hsl] at this
  · exfalso
    have hlt : lefts[t].hi < thin.length := by omega
    have st : size t = a.points.card := F.size_eq (by omega) ha
    have su : size u = b.points.card := F.size_eq hu hb
    have mono : size lefts[t].hi ≤ size u := sorted_mono hsort (by omega) (by rw [sub_eq', len_eq]; omega)
    rcases hsize with h | h
    · omega
    · omega

theorem join_swap {a b : Row} (sa : a.Stable) (sb : b.Stable)
    (h : ∀ e : Rename, (b.join (a.act e)).points = univ ∨ Represents rows (b.join (a.act e)))
    (e : Rename) : (a.join (b.act e)).points = univ ∨ Represents rows (a.join (b.act e)) := by
  have eq : a.join (b.act e) = (b.join (a.act e.symm)).act e := by
    rw [Row.act_join, Row.act_trans, Equiv.symm_trans_self, Row.act_id]
    exact join_comm_stable sa (sb.act e)
  rw [eq]
  rcases h e.symm with h | h
  · left
    change (b.join (a.act e.symm)).points.image (rename e) = univ
    rw [h]
    exact image_univ_of_surjective (rename_onto e)
  · right
    exact (represents_iff _ _).mpr (((represents_iff _ _).mp h).act e)

theorem Facts.tail_closed (F : Facts) (W : windowsOk = true) (C : ∀ c ∈ chunks, check c = true) :
    tailClosed = true := by
  have all : ∀ a ∈ rest, ∀ b ∈ rest, JoinTest a b := by
    intro a ha b hb hcard hra hrb _ e
    obtain ⟨qa, fa⟩ := Packed.field_of_mem ha
    obtain ⟨qb, fb⟩ := Packed.field_of_mem hb
    obtain ⟨t, ht, rfl⟩ := thin_of_field fa hra
    obtain ⟨u, hu, rfl⟩ := thin_of_field fb hrb
    have sa := rows_stable a (List.mem_cons_of_mem _ ha)
    have sb := rows_stable b (List.mem_cons_of_mem _ hb)
    rcases Nat.le_total t u with h | h
    · exact F.ordered W C h hu fa fb hcard e
    · exact join_swap sa sb (fun e' => F.ordered W C h ht fb fa (by omega) e') e
  exact decide_eq_true ⟨fun a ha => all a ha a ha,
    List.pairwise_of_forall_mem_list fun a ha b hb => all a ha b hb⟩

end MarkedTreeCut.FivePalette.Register.Tail
