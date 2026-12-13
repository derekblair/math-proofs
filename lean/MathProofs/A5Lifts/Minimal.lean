import MathProofs.A5Lifts.Cover

/-!
# Excluding shorter cycles

Specialization of the path-splitting proof in `ErdosGyarfas/LinearC3/Sharpness.lean`.
Enumerate two simple half-paths based at a minimum projected vertex on sheet zero.
Only pairs with a common endpoint and disjoint interiors can form a simple cycle.
-/
namespace A5Lifts
open EGLinearC3

def Valid (B : BaseKind) (a : List ℕ) : Prop :=
  a.length = B.numChords ∧ ∀ x ∈ a, x < 60

instance (B : BaseKind) (a : List ℕ) : Decidable (Valid B a) := by
  unfold Valid
  infer_instance

private noncomputable def index (g : A) : ℕ := (elem_surjective g).choose

private theorem index_lt (g : A) : index g < 60 := (elem_surjective g).choose_spec.1

@[simp] private theorem elem_index (g : A) : elem (index g) = g :=
  (elem_surjective g).choose_spec.2

private theorem index_elem {k : ℕ} (hk : k < 60) : index (elem k) = k :=
  elem_inj (index_lt _) hk (elem_index _)

private theorem index_one : index 1 = 0 := by
  simpa using index_elem (by decide : 0 < 60)

private noncomputable def encVert {B : BaseKind} (x : Vertex B) : ℕ × ℕ :=
  (x.1.val, index x.2)

private theorem encVert_injective {B : BaseKind} : Function.Injective (encVert (B := B)) := by
  intro x y h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext ha) (by simpa using congrArg elem hb)

theorem step_lt {B : BaseKind} {a : List ℕ} (ha : Valid B a)
    (u v : ℕ) {t : ℕ} (ht : t < 60) : step B a u t v < 60 := by
  have aux (i : ℕ) (hi : i < B.numChords) (f : Bool) :
      (match a[i]? with
       | none => 60
       | some x => if x < 60 then mul t (if f then x else rev x) else 60) < 60 := by
    have hi' : i < a.length := by rw [ha.1]; exact hi
    have hx := ha.2 _ (List.getElem_mem hi')
    simp only [List.getElem?_eq_getElem hi', hx, ↓reduceIte]
    exact mul_lt ht (by split <;> first | exact hx | exact rev_lt hx)
  unfold step BaseKind.chordLookup
  by_cases h : u < v
  · simp only [h, ↓reduceIte]
    cases he : B.chordIdxOrdered u v with
    | none => exact ht
    | some i => exact aux i (BaseKind.chordIdxOrdered_lt he) true
  · simp only [h, ↓reduceIte]
    cases he : B.chordIdxOrdered v u with
    | none => exact ht
    | some i => exact aux i (BaseKind.chordIdxOrdered_lt he) false

private theorem step_encVert (B : BaseKind) {a : List ℕ} (ha : Valid B a)
    (x y : Vertex B) (h : (lift B (labels B a)).Adj x y) :
    (y.1.val, step B a x.1 (index x.2) y.1) = encVert y := by
  have hs := step_lt ha x.1 y.1 (index_lt x.2)
  refine Prod.ext rfl ?_
  change step B a x.1 (index x.2) y.1 = index y.2
  rw [← index_elem hs, step_sound (u := x.1) (v := y.1) (c := labels B a)
    (fun _ _ => rfl) (index_lt _) hs, elem_index, ← h.2]

/-- All valid neighbors of `(u, t)` with base vertex `v ≥ minV`. -/
def neighbors (B : BaseKind) (a : List ℕ) (minV u t : ℕ) : List (ℕ × ℕ) :=
  ((List.range B.numVerts).filter (fun v => Nat.ble minV v && B.adjBool u v)).map
    (fun v => (v, step B a u t v))

/-- Enumerate all simple `d`-step paths starting at `(minV, 0)` with all base vertices `≥ minV`,
stored in reverse order (current endpoint at head, `(minV, 0)` at tail). -/
def simplePaths (B : BaseKind) (a : List ℕ) (minV : ℕ) :
    ℕ → List (List (ℕ × ℕ))
  | 0 => [[(minV, 0)]]
  | d + 1 =>
      (simplePaths B a minV d).flatMap (fun path =>
        match path with
        | [] => []
        | (u, t) :: _ =>
            (neighbors B a minV u t).filterMap (fun nxt =>
              if !path.contains nxt then some (nxt :: path) else none))

private def compatible (minV : ℕ) (p q : List (ℕ × ℕ)) : Bool :=
  match p, q with
  | end1 :: rest1, end2 :: rest2 =>
      if end1 == end2 then
        rest1.any (fun v => v != (minV, 0) && rest2.contains v)
      else true
  | _, _ => true

private def bit (i : ℕ) (p : List (ℕ × ℕ)) := (p.head?.getD (0,0)).2.testBit i

/-- Split by low bits of the terminal sheet before checking pairs. This preserves
every pair with the same endpoint, independently of the number of bits used. -/
private def separate (m : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | 0, ps => ps.all fun p => ps.all (compatible m p)
  | k+1, ps => separate m k (ps.filter (bit k)) &&
      separate m k (ps.filter fun p => !bit k p)

private theorem separate_sound {m n : ℕ} {ps : List (List (ℕ × ℕ))}
    (h : separate m n ps = true) {p q} (hp : p ∈ ps) (hq : q ∈ ps)
    (e : p.head? = q.head?) : compatible m p q = true := by
  induction n generalizing ps with
  | zero =>
    rw [separate] at h
    exact List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  | succ n ih =>
    rw [separate, Bool.and_eq_true] at h
    have same : bit n p = bit n q := by simp [bit, e]
    cases b : bit n q with
    | true => exact ih h.1 (List.mem_filter.mpr ⟨hp, same.trans b⟩) (List.mem_filter.mpr ⟨hq, b⟩)
    | false =>
      exact ih h.2 (List.mem_filter.mpr ⟨hp, by simp [same, b]⟩)
        (List.mem_filter.mpr ⟨hq, by simp [b]⟩)

/-- Exclude two half-paths with common endpoint and disjoint interiors. -/
def noShortCycleMITM (B : BaseKind) (a : List ℕ) (h : ℕ) : Bool :=
  every B.numVerts fun m => separate m 5 (simplePaths B a m h)

private theorem simplePaths_complete (B : BaseKind) {a : List ℕ} (ha : Valid B a) (minV : ℕ) (d : ℕ)
    (path : Fin (d + 1) → Vertex B)
    (hstart : encVert (path 0) = (minV, 0))
    (hmin : ∀ k, minV ≤ (path k).1.val)
    (hinj : Function.Injective path)
    (hadj : ∀ k : Fin d, (lift B (labels B a)).Adj
      (path ⟨k.val, by omega⟩) (path ⟨k.val + 1, by omega⟩)) :
    ((List.finRange (d + 1)).map (fun k => encVert (path k))).reverse ∈
      simplePaths B a minV d := by
  induction d with
  | zero =>
    simp [simplePaths, List.finRange_succ, hstart]
  | succ d ih =>
    let pref : Fin (d + 1) → Vertex B :=
      fun k => path ⟨k.val, by omega⟩
    have hpref_mem : ((List.finRange (d + 1)).map (fun k => encVert (pref k))).reverse ∈
        simplePaths B a minV d :=
      ih pref hstart (fun k => hmin ⟨k.val, by omega⟩)
        (fun x y hxy => Fin.ext (by have := congrArg Fin.val (hinj hxy); exact this))
        (fun k => hadj ⟨k.val, by omega⟩)
    set Lpref := ((List.finRange (d + 1)).map (fun k => encVert (pref k))).reverse
    have hLfull : ((List.finRange (d + 2)).map (fun k => encVert (path k))).reverse =
        encVert (path ⟨d + 1, by omega⟩) :: Lpref := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
      simp only [Lpref, pref, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.map_map, Function.comp_def]
      rfl
    rw [hLfull]
    unfold simplePaths
    rw [List.mem_flatMap]
    refine ⟨Lpref, hpref_mem, ?_⟩
    have hhead : ∃ tail, Lpref = encVert (path ⟨d, by omega⟩) :: tail := by
      have h1 : Lpref = encVert (pref ⟨d, by omega⟩) ::
          ((List.finRange d).map (fun k => encVert (pref ⟨k.val, by omega⟩))).reverse := by
        dsimp only [Lpref]
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.map_map, Function.comp_def]
        rfl
      exact ⟨_, h1⟩
    rcases hhead with ⟨tail, htail⟩
    rw [htail]
    dsimp only
    rw [List.mem_filterMap]
    refine ⟨encVert (path ⟨d + 1, by omega⟩), ?_, ?_⟩
    · unfold neighbors
      rw [List.mem_map]
      refine ⟨(path ⟨d + 1, by omega⟩).1.val, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨List.mem_range.2 (path ⟨d + 1, by omega⟩).1.isLt, ?_⟩
        rw [Bool.and_eq_true, Nat.ble_eq]
        refine ⟨hmin ⟨d + 1, by omega⟩, ?_⟩
        exact (B.adjBool_eq_true_iff _ _).2 (hadj ⟨d, by omega⟩).1
      · exact step_encVert B ha _ _ (hadj ⟨d, by omega⟩)
    · have hnotmem : (encVert (path ⟨d, by omega⟩) :: tail).contains
          (encVert (path ⟨d + 1, by omega⟩)) = false := by
        rw [← htail]
        rw [Bool.eq_false_iff]
        intro hmem
        have hm := List.mem_reverse.1 (List.contains_iff_mem.1 hmem)
        rw [List.mem_map] at hm
        rcases hm with ⟨k, _, hk⟩
        have heq := hinj (encVert_injective hk)
        have hval := congrArg Fin.val heq
        dsimp only [pref] at hval
        omega
      rw [hnotmem]
      rfl

/-- Left-translation by `g⁻¹` preserves adjacency in `voltageLift`. -/
private theorem voltageLift_adj_left_mul {V H : Type*} [Group H]
    {G : SimpleGraph V} {α : V → V → H} (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (c : H) {x y : V × H}
    (hadj : (voltageLift G α hα).Adj x y) :
    (voltageLift G α hα).Adj (x.1, c * x.2) (y.1, c * y.2) := by
  rcases hadj with ⟨h1, h2⟩
  exact ⟨h1, by rw [h2, mul_assoc]⟩

/-- Soundness of the meet-in-the-middle checker: `noShortCycleMITM ... h = true` implies
no simple cycle of length `2 * h` (`h ≥ 2`). -/
theorem noShortCycleMITM_sound (B : BaseKind) {a : List ℕ} (ha : Valid B a) {h : ℕ} (hh : 2 ≤ h)
    (hcheck : noShortCycleMITM B a h = true) :
    ¬ HasSimpleCycle (lift B (labels B a)).Adj (2 * h) := by
  intro ⟨_, v, hinj, hadj⟩
  have hpos : 0 < 2 * h := by omega
  have : NeZero (2 * h) := ⟨by omega⟩
  have hne : (Finset.univ : Finset (Fin (2 * h))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  -- Pick `k₀` minimizing `(v k).1.val`.
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin (2 * h) => (v k).1.val) hne
  set minV := (v k₀).1.val
  set g₀ := (v k₀).2
  have hminV_lt : minV < B.numVerts := (v k₀).1.isLt
  -- Rotate by `k₀` and left-translate by `g₀⁻¹`.
  let rot : Fin (2 * h) → Fin (2 * h) := fun m => ⟨(k₀.val + m.val) % (2 * h), Nat.mod_lt _ hpos⟩
  have hrot_inj : Function.Injective rot := by
    intro m₁ m₂ hm
    have hv : (k₀.val + m₁.val) % (2 * h) = (k₀.val + m₂.val) % (2 * h) := by
      simpa [rot] using congrArg Fin.val hm
    have hk0 := k₀.isLt; have hm1 := m₁.isLt; have hm2 := m₂.isLt
    apply Fin.ext
    by_cases h1 : k₀.val + m₁.val < 2 * h <;> by_cases h2 : k₀.val + m₂.val < 2 * h
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_next : ∀ m : Fin (2 * h), next (rot m) = rot (next m) := by
    intro m
    apply Fin.ext
    change ((k₀.val + m.val) % (2 * h) + 1) % (2 * h) = (k₀.val + (m.val + 1) % (2 * h)) % (2 * h)
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  let w : Fin (2 * h) → Vertex B :=
    fun m => ((v (rot m)).1, g₀⁻¹ * (v (rot m)).2)
  have hw_inj : Function.Injective w := by
    intro m₁ m₂ hm
    dsimp only [w] at hm
    have h1 : (v (rot m₁)).1 = (v (rot m₂)).1 := (Prod.mk.inj hm).1
    have h2 : (v (rot m₁)).2 = (v (rot m₂)).2 := mul_left_cancel (Prod.mk.inj hm).2
    exact hrot_inj (hinj (Prod.ext h1 h2))
  have hw_adj : ∀ m : Fin (2 * h), (lift B (labels B a)).Adj (w m) (w (next m)) := by
    intro m
    have h := voltageLift_adj_left_mul (gaugedVoltage_symm B _) g₀⁻¹ (hadj (rot m))
    simpa only [lift, w, hrot_next] using h
  have hw_min : ∀ m : Fin (2 * h), minV ≤ (w m).1.val := fun m => hk₀_min (rot m) (Finset.mem_univ _)
  have hw0 : encVert (w 0) = (minV, 0) := by
    have h0 : rot 0 = k₀ := Fin.ext (by
      change (k₀.val + 0) % (2 * h) = k₀.val
      rw [add_zero, Nat.mod_eq_of_lt k₀.isLt])
    have hinv : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
    unfold encVert w
    rw [h0]
    change (minV, index (g₀⁻¹ * g₀)) = (minV, 0)
    rw [hinv, index_one]
  -- Two simple `h`-paths from `w 0` to `w h`: forward `P₁` and backward `P₂`.
  let p1 : Fin (h + 1) → Vertex B :=
    fun k => w ⟨k.val, by have := k.isLt; omega⟩
  let p2 : Fin (h + 1) → Vertex B :=
    fun k => if hk : k.val = 0 then w 0 else w ⟨2 * h - k.val, by have := k.isLt; omega⟩
  have hp1_mem : ((List.finRange (h + 1)).map (fun k => encVert (p1 k))).reverse ∈
      simplePaths B a minV h := by
    refine simplePaths_complete B ha minV h p1 hw0 (fun k => hw_min _) ?_ ?_
    · intro x y hxy
      exact Fin.ext (by have := congrArg Fin.val (hw_inj hxy); exact this)
    · intro k
      have hklt := k.isLt
      have hadj_k := hw_adj ⟨k.val, by omega⟩
      have hsucc : next (⟨k.val, by omega⟩ : Fin (2 * h)) = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext
        change (k.val + 1) % (2 * h) = k.val + 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsucc] at hadj_k
      exact hadj_k
  have hp2_mem : ((List.finRange (h + 1)).map (fun k => encVert (p2 k))).reverse ∈
      simplePaths B a minV h := by
    refine simplePaths_complete B ha minV h p2 (by simp [p2, hw0])
      (fun k => by dsimp only [p2]; split_ifs <;> exact hw_min _) ?_ ?_
    · intro x y hxy
      have hxlt := x.isLt; have hylt := y.isLt
      dsimp only [p2] at hxy
      split_ifs at hxy with hx hy hy
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val (hw_inj hxy); simp only [Fin.val_zero] at hv; omega
      · have hv := congrArg Fin.val (hw_inj hxy); simp only [Fin.val_zero] at hv; omega
      · have hv := congrArg Fin.val (hw_inj hxy); dsimp only at hv; omega
    · intro k
      have hklt := k.isLt
      dsimp only [p2]
      by_cases hk0 : k.val = 0
      · simp only [hk0, dite_true, show ¬ (0 + 1 = 0) by omega, dite_false]
        have hadj_k := (lift B (labels B a)).symm.symm _ _ (hw_adj ⟨2 * h - 1, by omega⟩)
        have hwrap : next (⟨2 * h - 1, by omega⟩ : Fin (2 * h)) = 0 := by
          apply Fin.ext
          change ((2 * h - 1) + 1) % (2 * h) = 0
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hwrap] at hadj_k
        exact hadj_k
      · simp only [hk0, dite_false, show ¬ (k.val + 1 = 0) by omega]
        have hadj_k := (lift B (labels B a)).symm.symm _ _
          (hw_adj ⟨2 * h - (k.val + 1), by omega⟩)
        have hstep : next (⟨2 * h - (k.val + 1), by omega⟩ : Fin (2 * h)) =
            ⟨2 * h - k.val, by omega⟩ := by
          apply Fin.ext
          change (2 * h - (k.val + 1) + 1) % (2 * h) = 2 * h - k.val
          rw [show 2 * h - (k.val + 1) + 1 = 2 * h - k.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hstep] at hadj_k
        exact hadj_k
  -- The two half-paths must meet again in their interiors.
  unfold noShortCycleMITM at hcheck
  have hmin_ok := every_iff.mp hcheck minV hminV_lt
  have hrev1 : ((List.finRange (h + 1)).map (fun k => encVert (p1 k))).reverse =
      encVert (w ⟨h, by omega⟩) :: ((List.finRange h).map (fun k => encVert (p1 ⟨k.val, by omega⟩))).reverse := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
    simp only [p1, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_map, Function.comp_def]
    rfl
  have hrev2 : ((List.finRange (h + 1)).map (fun k => encVert (p2 k))).reverse =
      encVert (w ⟨h, by omega⟩) :: ((List.finRange h).map (fun k => encVert (p2 ⟨k.val, by omega⟩))).reverse := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
    simp only [p2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_map, Function.comp_def, Fin.val_last,
      show ¬ (h = 0) by omega, dite_false, show 2 * h - h = h by omega]
    rfl
  have hpair_ok := separate_sound hmin_ok hp1_mem hp2_mem (by rw [hrev1, hrev2]; rfl)
  rw [hrev1, hrev2, compatible] at hpair_ok
  simp only [beq_self_eq_true, ite_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hpair_ok
  rcases hpair_ok with ⟨v0, hv0_mem1, hv0_ne0, hv0_mem2⟩
  have hm1 := List.mem_reverse.1 hv0_mem1
  have hm2 := List.mem_reverse.1 (List.contains_iff_mem.1 hv0_mem2)
  rw [List.mem_map] at hm1 hm2
  rcases hm1 with ⟨a1, _, ha1⟩
  rcases hm2 with ⟨a2, _, ha2⟩
  have ha1_ne0 : a1.val ≠ 0 := by
    intro h0
    apply hv0_ne0
    rw [← ha1]
    have : (⟨a1.val, by omega⟩ : Fin (2 * h)) = 0 := Fin.ext h0
    simpa [p1, this] using hw0
  have ha2_ne0 : a2.val ≠ 0 := by
    intro h0
    apply hv0_ne0
    rw [← ha2]
    simp [p2, h0, hw0]
  have heq : p1 ⟨a1.val, by omega⟩ = p2 ⟨a2.val, by omega⟩ :=
    encVert_injective (ha1.trans ha2.symm)
  dsimp only [p1, p2] at heq
  simp only [ha2_ne0, dite_false] at heq
  have hidx_eq := congrArg Fin.val (hw_inj heq)
  dsimp only at hidx_eq
  omega

end A5Lifts
