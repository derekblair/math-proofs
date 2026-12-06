module

public import K4D9U5.Cert

/-!
K4D9U5.CertX — extended certificate checker for the (4,3) labelling search `recL` (K4D9U5 copy by nu3/mknu.py; native, Neon review pending). Core Lean only.
Extends K4D9U5.Cert by three certificate shortcuts, each proved sound against `recL` itself (so `check43`, `wcheck` and the
graph-level soundness theorem are unchanged):
* early cap (inside `.node`): a child whose partial labelling already has #{a : u ∈ lam a} > cap_u is skipped (`capAny`);
* `.r2E u a b` (early-R2, exp01): at a partial labelling, ab is a C[Q]-edge with both ends labelled, u ∉ lam a ∪ lam b, a and b
  both in `bmask`, and m_u > #{a : u ∈ lam a} + #(unlabelled vertices); every completion then fails R2;
* `.fullD` (erratum E6): `wcheck` refuted through the cover-DFS list `DF` (covers of the u-uncovered C[Q]-edges avoiding
  `bmask` and keeping `hamfree`), instead of the `List.range (2^q)` filter in `Ctx.adm`. Every admissible S contains some
  element of `DF`, so size and compatibility bounds over `DF` transfer to `adm`.
`chkX_sound`: chkX c rest asg t = true → invB rest asg = true → c.recL rest asg = false.
-/

@[expose] public section
namespace K4D9U5
open K4D9C5

/-! ### bit lemmas -/

theorem mem_zeroX (i : Nat) : mem 0 i = false := by
  rw [mem_iff_testBit]; simp

theorem mem_orX (a b i : Nat) : mem (a ||| b) i = (mem a i || mem b i) := by
  simp only [mem_iff_testBit, Nat.testBit_or]

theorem mem_two_pow (k i : Nat) : mem (2 ^ k) i = decide (k = i) := by
  rw [mem_iff_testBit, Nat.testBit_two_pow]

/-- bit-subset -/
def SubX (d S : Nat) : Prop := ∀ i, mem d i = true → mem S i = true

theorem and_zero_sub {X T d : Nat} (h : (X &&& T == 0) = true) (hs : SubX d T) : (X &&& d == 0) = true := by
  have hT : X &&& T = 0 := by simpa using h
  have : X &&& d = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    have h1 := congrArg (fun n => Nat.testBit n i) hT
    simp only [Nat.testBit_and, Nat.zero_testBit] at h1
    cases hd : d.testBit i
    · simp
    · have := hs i (by rw [mem_iff_testBit]; exact hd)
      rw [mem_iff_testBit] at this
      rw [this] at h1
      simpa using h1
  simp [this]

theorem mem_false_of_and_zero {S B i : Nat} (h : (S &&& B == 0) = true) (hS : mem S i = true) : mem B i = false := by
  cases hB : mem B i
  · rfl
  · rw [and_ne_zero hS hB] at h; exact absurd h (by decide)

/-! ### hamfree / compat antitone, popc monotone -/

theorem hamfree_subX (c : Ctx) {d S : Nat} (h : c.hamfree S = true) (hs : SubX d S) : c.hamfree d = true := by
  unfold Ctx.hamfree at *
  rw [List.all_eq_true] at *
  intro a ha
  have := h a ha
  cases hd : mem d a
  · simp
  · have hSa := hs a hd
    rw [hSa] at this
    simp only [Bool.not_true, Bool.false_or] at this
    simpa using and_zero_sub this hs

theorem compat_sub (c : Ctx) {u v S T d e : Nat} (h : c.compat u S v T = true) (hd : SubX d S) (he : SubX e T) :
    c.compat u d v e = true := by
  unfold Ctx.compat at *
  rw [List.all_eq_true] at *
  intro a ha
  have := h a ha
  cases hda : mem d a
  · simp
  · rw [hd a hda] at this
    simp only [Bool.not_true, Bool.false_or] at this
    simpa using and_zero_sub this he

theorem popc_sub {d S : Nat} (hs : SubX d S) : ∀ n, popc n d ≤ popc n S := by
  intro n
  induction n with
  | zero => simp [popc]
  | succ n ih =>
    simp only [popc]
    cases hdn : mem d n
    · simp only [Bool.false_eq_true, if_false]; omega
    · rw [hs n hdn]; simp only [if_true]; omega

/-! ### cover DFS -/

def covD (c : Ctx) (B : Nat) : List (Nat × Nat) → Nat → List Nat
  | [], cur => [cur]
  | e :: es, cur =>
    if mem cur e.1 || mem cur e.2 then covD c B es cur
    else
      (if !mem B e.1 && c.hamfree (cur ||| 2 ^ e.1) then covD c B es (cur ||| 2 ^ e.1) else []) ++
      (if !mem B e.2 && c.hamfree (cur ||| 2 ^ e.2) then covD c B es (cur ||| 2 ^ e.2) else [])

theorem sub_or_pow {cur S k : Nat} (h1 : SubX cur S) (h2 : mem S k = true) : SubX (cur ||| 2 ^ k) S := by
  intro i hi
  rw [mem_orX, mem_two_pow, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact h1 i hi
  · have : k = i := of_decide_eq_true hi
    subst this; exact h2

theorem covD_sound (c : Ctx) (B S : Nat) (hB : ∀ i, mem S i = true → mem B i = false) (hH : c.hamfree S = true) :
    ∀ (es : List (Nat × Nat)) (cur : Nat), SubX cur S → (∀ e ∈ es, (mem S e.1 || mem S e.2) = true) →
      ∃ d ∈ covD c B es cur, SubX d S := by
  intro es
  induction es with
  | nil => intro cur hc _; exact ⟨cur, by simp [covD], hc⟩
  | cons e es ih =>
    intro cur hc hes
    have hes' : ∀ e' ∈ es, (mem S e'.1 || mem S e'.2) = true := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    unfold covD
    split
    · exact ih cur hc hes'
    · have he := hes e (by simp)
      rw [Bool.or_eq_true] at he
      rcases he with he | he
      · have hs := sub_or_pow hc he
        obtain ⟨d, hd, hds⟩ := ih _ hs hes'
        refine ⟨d, List.mem_append_left _ ?_, hds⟩
        rw [if_pos]; exact hd
        rw [hB _ he, hamfree_subX c hH hs]; rfl
      · have hs := sub_or_pow hc he
        obtain ⟨d, hd, hds⟩ := ih _ hs hes'
        refine ⟨d, List.mem_append_right _ ?_, hds⟩
        rw [if_pos]; exact hd
        rw [hB _ he, hamfree_subX c hH hs]; rfl

def unc (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : List (Nat × Nat) :=
  c.cq.filter fun e => !mem (lookup asg e.1) u && !mem (lookup asg e.2) u

def DF (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : List Nat := covD c (c.bmask asg u) (unc c asg u) 0

theorem adm_DF (c : Ctx) (asg : List (Nat × Nat)) (u S : Nat) (hS : S ∈ c.adm asg u) : ∃ d ∈ DF c asg u, SubX d S := by
  unfold Ctx.adm at hS
  simp only [List.mem_filter, Bool.and_eq_true] at hS
  obtain ⟨_, ⟨⟨hSB, hH⟩, hcov⟩, _⟩ := hS
  apply covD_sound c _ S (fun i hi => mem_false_of_and_zero hSB hi) hH
  · intro i hi; rw [mem_zeroX] at hi; exact absurd hi (by decide)
  · intro e he
    unfold unc at he
    rw [List.mem_filter] at he
    obtain ⟨he, hu⟩ := he
    unfold Ctx.coverOK at hcov
    have := List.all_eq_true.1 hcov e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    rw [hu.1, hu.2] at this
    simpa using this

/-! ### minL -/

theorem foldl_min_mem : ∀ (xs : List Nat) (x : Nat), xs.foldl min x ∈ x :: xs := by
  intro xs
  induction xs with
  | nil => intro x; simp
  | cons y ys ih =>
    intro x
    simp only [List.foldl_cons]
    have := ih (min x y)
    rcases List.mem_cons.1 this with h | h
    · rw [h]
      rcases Nat.le_total x y with hxy | hxy
      · rw [Nat.min_eq_left hxy]; simp
      · rw [Nat.min_eq_right hxy]; simp
    · simp [h]

theorem minL_mem : ∀ (l : List Nat), l ≠ [] → minL l ∈ l := by
  intro l hl
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact foldl_min_mem xs x

/-! ### wD : refutation of wcheck through DF -/

def gate (nu nv u v : Nat) : Bool :=
  !(decide (v < u) || nu == 0 || nv == 0) && !(u == v && decide (nu < 2)) && !(u != v && decide (max nu nv < 2))

def wD (c : Ctx) (asg : List (Nat × Nat)) : Bool :=
  let nW := fun u => c.m.getD u 0 - cntU c asg u
  let free := (List.range c.q).foldl (fun s b => s + (9 - popc 5 (lookup asg b) - getL c.degQ b)) 0
  (List.range 5).any (fun u => decide (cntU c asg u > capU c.F u)) ||
  (List.range 5).any (fun u => decide (nW u > 0) &&
      ((DF c asg u).isEmpty || (DF c asg u).all fun d => decide (nW u * popc c.q d > free))) ||
  (List.range 5).any (fun u => (List.range 5).any fun v =>
      gate (nW u) (nW v) u v && (DF c asg u).all fun d => (DF c asg v).all fun d' => !c.compat u d v d')

theorem wD_sound (c : Ctx) (asg : List (Nat × Nat)) (h : wD c asg = true) : c.wcheck asg = false := by
  unfold wD at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
    exact wcheck_cap c asg u (List.mem_range.1 hu) (of_decide_eq_true hc)
  · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hpos, hc⟩ := hc
    unfold Ctx.wcheck
    dsimp only
    split
    · rfl
    · rw [if_pos]
      refine List.any_eq_true.2 ⟨u, hu, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨hpos, ?_⟩
      rcases hc with hc | hc
      · left
        rw [List.isEmpty_iff] at hc ⊢
        rw [List.eq_nil_iff_forall_not_mem]
        intro S hS
        obtain ⟨d, hd, _⟩ := adm_DF c asg u S hS
        rw [hc] at hd; simp at hd
      · by_cases hA : c.adm asg u = []
        · left; rw [hA]; rfl
        · right
          have hne : (c.adm asg u).map (popc c.q) ≠ [] := by
            intro h0; exact hA (List.map_eq_nil_iff.1 h0)
          have hm := minL_mem _ hne
          rw [List.mem_map] at hm
          obtain ⟨S, hS, hSeq⟩ := hm
          obtain ⟨d, hd, hds⟩ := adm_DF c asg u S hS
          have h1 := of_decide_eq_true (List.all_eq_true.1 hc d hd)
          have h2 := popc_sub hds c.q
          rw [← hSeq]
          apply decide_eq_true
          have := Nat.mul_le_mul_left (c.m.getD u 0 - cntU c asg u) h2
          simp only [cntU] at h1 this ⊢
          omega
  · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
    obtain ⟨v, hv, hc⟩ := List.any_eq_true.1 hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hg, hall⟩ := hc
    unfold Ctx.wcheck
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [Bool.eq_false_iff]; intro hA
        have h1 := List.all_eq_true.1 (List.all_eq_true.1 hA u hu) v hv
        unfold gate at hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        obtain ⟨⟨g1, g2⟩, g3⟩ := hg
        simp only [cntU] at g1 g2 g3 hall
        rw [if_neg (fun hh => Bool.noConfusion (hh.symm.trans g1)), if_neg (fun hh => Bool.noConfusion (hh.symm.trans g2)), if_neg (fun hh => Bool.noConfusion (hh.symm.trans g3))] at h1
        obtain ⟨S, hS, hST⟩ := List.any_eq_true.1 h1
        obtain ⟨T, hT, hc⟩ := List.any_eq_true.1 hST
        obtain ⟨d, hd, hds⟩ := adm_DF c asg u S hS
        obtain ⟨d', hd', hds'⟩ := adm_DF c asg v T hT
        have := List.all_eq_true.1 (List.all_eq_true.1 hall d hd) d' hd'
        rw [compat_sub c hc hds hds'] at this
        exact absurd this (by decide)

/-! ### extensions of a partial labelling -/

def assignedB (asg : List (Nat × Nat)) (x : Nat) : Bool := asg.any fun p => p.1 == x

def invB (rest : List Nat) (asg : List (Nat × Nat)) : Bool := decide rest.Nodup && rest.all fun x => !assignedB asg x

theorem lookup_cons_ne (a la x : Nat) (asg : List (Nat × Nat)) (h : a ≠ x) : lookup ((a, la) :: asg) x = lookup asg x := by
  unfold lookup
  rw [List.find?_cons]
  have : (a == x) = false := by simpa using h
  simp only [this]

theorem lookup_unassigned (asg : List (Nat × Nat)) (x : Nat) (h : assignedB asg x = false) : lookup asg x = 0 := by
  unfold lookup
  have : asg.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]
    intro p hp
    unfold assignedB at h
    rw [List.any_eq_false] at h
    exact h p hp
  rw [this]

theorem filter_len_mono {α : Type} (p p' : α → Bool) : ∀ (l : List α), (∀ x ∈ l, p x = true → p' x = true) →
    (l.filter p).length ≤ (l.filter p').length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons y ys ih =>
    intro h
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases hp : p y
    · cases hp' : p' y <;> simp <;> omega
    · rw [h y (by simp) hp]; simp; omega

theorem filter_len_le_succ {α : Type} (p p' : α → Bool) (a : α) : ∀ (l : List α), l.Nodup →
    (∀ x ∈ l, p' x = true → p x = true ∨ x = a) → (l.filter p').length ≤ (l.filter p).length + 1 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons y ys ih =>
    intro hnd h
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hya : y = a
    · subst hya
      have hm := filter_len_mono p' p ys (fun x hx hx' => by
        rcases h x (List.mem_cons_of_mem _ hx) hx' with h1 | h1
        · exact h1
        · subst h1; exact absurd hx hnd.1)
      cases p' y <;> cases p y <;> simp <;> omega
    · have ih' := ih hnd.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hp' : p' y
      · cases p y <;> simp <;> omega
      · rcases h y (by simp) hp' with h1 | h1
        · rw [h1]; simp; omega
        · exact absurd h1 hya

theorem cnt_mono_cons (c : Ctx) (asg : List (Nat × Nat)) (a la u : Nat) (ha : assignedB asg a = false) :
    cntU c asg u ≤ cntU c ((a, la) :: asg) u := by
  unfold cntU
  apply filter_len_mono
  intro x _ hx
  by_cases hax : a = x
  · subst hax; rw [lookup_unassigned asg a ha, mem_zeroX] at hx; exact absurd hx (by decide)
  · rw [lookup_cons_ne a la x asg hax]; exact hx

theorem cnt_le_cons (c : Ctx) (asg : List (Nat × Nat)) (a la u : Nat) :
    cntU c ((a, la) :: asg) u ≤ cntU c asg u + 1 := by
  unfold cntU
  apply filter_len_le_succ _ _ a _ List.nodup_range
  intro x _ hx
  by_cases hax : a = x
  · right; exact hax.symm
  · left; rw [lookup_cons_ne a la x asg hax] at hx; exact hx

theorem foldl_mem {α : Type} (i : Nat) (F : Nat → α → Nat) (Q : α → Prop)
    (hF : ∀ acc x, mem (F acc x) i = true ↔ (mem acc i = true ∨ Q x)) :
    ∀ (l : List α) (init : Nat), mem (l.foldl F init) i = true ↔ (mem init i = true ∨ ∃ x ∈ l, Q x) := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons y ys ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, hF]
    constructor
    · rintro ((h | h) | ⟨x, hx, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, by simp, h⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hq⟩
    · rintro (h | ⟨x, hx, hq⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl (Or.inr hq)
        · exact Or.inr ⟨x, hx, hq⟩

theorem mem_bmask (c : Ctx) (asg : List (Nat × Nat)) (u i : Nat) :
    mem (c.bmask asg u) i = true ↔ ∃ b ∈ List.range c.q, ∃ v ∈ List.range 5,
      mem (lookup asg b) v = true ∧ mem (((c.r2bad.getD u []).getD b []).getD v 0) i = true := by
  unfold Ctx.bmask
  have hin : ∀ acc b, mem ((List.range 5).foldl (fun acc2 v => if mem (lookup asg b) v then
      acc2 ||| (((c.r2bad.getD u []).getD b []).getD v 0) else acc2) acc) i = true ↔
      (mem acc i = true ∨ ∃ v ∈ List.range 5, mem (lookup asg b) v = true ∧
        mem (((c.r2bad.getD u []).getD b []).getD v 0) i = true) := by
    intro acc b
    apply foldl_mem
    intro acc2 v
    split
    · rename_i hv; rw [mem_orX, Bool.or_eq_true]; simp [hv]
    · rename_i hv; simp [hv]
  rw [foldl_mem i _ _ hin, mem_zeroX]
  simp

theorem bmask_mono_cons (c : Ctx) (asg : List (Nat × Nat)) (a la u i : Nat) (ha : assignedB asg a = false)
    (h : mem (c.bmask asg u) i = true) : mem (c.bmask ((a, la) :: asg) u) i = true := by
  rw [mem_bmask] at *
  obtain ⟨b, hb, v, hv, h1, h2⟩ := h
  refine ⟨b, hb, v, hv, ?_, h2⟩
  by_cases hab : a = b
  · subst hab; rw [lookup_unassigned asg a ha, mem_zeroX] at h1; exact absurd h1 (by decide)
  · rw [lookup_cons_ne a la b asg hab]; exact h1

theorem invB_cons (a la : Nat) (rest : List Nat) (asg : List (Nat × Nat)) (h : invB (a :: rest) asg = true) :
    invB rest ((a, la) :: asg) = true ∧ assignedB asg a = false := by
  unfold invB at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, Bool.not_eq_true'] at h
  obtain ⟨hnd, ha, hall⟩ := h
  rw [List.nodup_cons] at hnd
  refine ⟨?_, ha⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hnd.2, ?_⟩
  rw [List.all_eq_true]
  intro x hx
  have hx' := List.all_eq_true.1 hall x hx
  have hne : a ≠ x := fun e => hnd.1 (e ▸ hx)
  unfold assignedB at *
  simp only [List.any_cons, Bool.not_eq_true'] at hx' ⊢
  rw [hx']
  simpa using hne

theorem assigned_cons (asg : List (Nat × Nat)) (a la x : Nat) (h : assignedB asg x = true) :
    assignedB ((a, la) :: asg) x = true := by
  unfold assignedB at *; simp [h]

/-! ### early rules -/

theorem capE_sound (c : Ctx) (u : Nat) (hu : u < 5) : ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    invB rest asg = true → cntU c asg u > capU c.F u → c.recL rest asg = false := by
  intro rest
  induction rest with
  | nil => intro asg _ h; unfold Ctx.recL; exact wcheck_cap c asg u hu h
  | cons a rest ih =>
    intro asg hinv h
    unfold Ctx.recL
    rw [List.any_eq_false]
    intro la _ hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hi, ha⟩ := invB_cons a la rest asg hinv
    have := ih ((a, la) :: asg) hi (Nat.lt_of_lt_of_le h (cnt_mono_cons c asg a la u ha))
    rw [this] at hc; exact absurd hc.2 (by decide)

theorem capAny_sound (c : Ctx) (rest : List Nat) (asg : List (Nat × Nat)) (hinv : invB rest asg = true)
    (h : ((List.range 5).any fun u => decide (cntU c asg u > capU c.F u)) = true) : c.recL rest asg = false := by
  obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
  exact capE_sound c u (List.mem_range.1 hu) rest asg hinv (of_decide_eq_true hc)

theorem r2E_sound (c : Ctx) (u a b : Nat) (hu : u < 5) (he : (a, b) ∈ c.cq) : ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    invB rest asg = true → c.m.getD u 0 > cntU c asg u + rest.length →
    assignedB asg a = true → assignedB asg b = true → mem (lookup asg a) u = false → mem (lookup asg b) u = false →
    mem (c.bmask asg u) a = true → mem (c.bmask asg u) b = true → c.recL rest asg = false := by
  intro rest
  induction rest with
  | nil =>
    intro asg _ hm _ _ hla hlb hBa hBb
    unfold Ctx.recL
    exact wcheck_r2 c asg u hu (by simp only [List.length_nil, Nat.add_zero] at hm; omega) (adm_nil c asg u a b he hla hlb hBa hBb)
  | cons x rest ih =>
    intro asg hinv hm hAa hAb hla hlb hBa hBb
    unfold Ctx.recL
    rw [List.any_eq_false]
    intro la _ hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hi, hx⟩ := invB_cons x la rest asg hinv
    have hxa : x ≠ a := fun e => by rw [e, hAa] at hx; exact absurd hx (by decide)
    have hxb : x ≠ b := fun e => by rw [e, hAb] at hx; exact absurd hx (by decide)
    have hcnt := cnt_le_cons c asg x la u
    have := ih ((x, la) :: asg) hi (by simp only [List.length_cons] at hm; omega)
      (assigned_cons asg x la a hAa) (assigned_cons asg x la b hAb)
      (by rw [lookup_cons_ne x la a asg hxa]; exact hla) (by rw [lookup_cons_ne x la b asg hxb]; exact hlb)
      (bmask_mono_cons c asg x la u a hx hBa) (bmask_mono_cons c asg x la u b hx hBb)
    rw [this] at hc; exact absurd hc.2 (by decide)

/-! ### extended certificates -/

inductive GX
  | skip
  | cap (u : Nat)
  | r2 (u a b : Nat)
  | full
  | fullD
  | r2E (u a b : Nat)
  | node (ch : List GX)

def capAny (c : Ctx) (asg : List (Nat × Nat)) : Bool := (List.range 5).any fun u => decide (cntU c asg u > capU c.F u)

def r2Eok (c : Ctx) (n : Nat) (asg : List (Nat × Nat)) (u a b : Nat) : Bool :=
  decide (u < 5) && decide (c.m.getD u 0 > cntU c asg u + n) && c.cq.contains (a, b) && assignedB asg a &&
    assignedB asg b && !mem (lookup asg a) u && !mem (lookup asg b) u && mem (c.bmask asg u) a && mem (c.bmask asg u) b

def chkX (c : Ctx) : List Nat → List (Nat × Nat) → GX → Bool
  | rest, asg, .r2E u a b => r2Eok c rest.length asg u a b
  | [], asg, .cap u => decide (u < 5) && decide (cntU c asg u > capU c.F u)
  | [], asg, .r2 u a b => r2ok c asg u a b
  | [], asg, .full => !c.wcheck asg
  | [], asg, .fullD => wD c asg
  | a :: rest, asg, .node ch =>
      (List.range 32).all fun la => !(cond c a la asg) || capAny c ((a, la) :: asg) || chkX c rest ((a, la) :: asg) (ch.getD la .skip)
  | _, _, _ => false

theorem r2Eok_sound (c : Ctx) (rest : List Nat) (asg : List (Nat × Nat)) (u a b : Nat) (hinv : invB rest asg = true)
    (h : r2Eok c rest.length asg u a b = true) : c.recL rest asg = false := by
  simp only [r2Eok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu, hm⟩, he⟩, hAa⟩, hAb⟩, hla⟩, hlb⟩, hBa⟩, hBb⟩ := h
  exact r2E_sound c u a b hu (List.contains_iff_mem.1 he) rest asg hinv hm hAa hAb hla hlb hBa hBb

theorem chkX_sound (c : Ctx) : ∀ (rest : List Nat) (asg : List (Nat × Nat)) (t : GX),
    invB rest asg = true → chkX c rest asg t = true → c.recL rest asg = false := by
  intro rest
  induction rest with
  | nil =>
    intro asg t hinv h
    cases t with
    | r2E u a b => exact r2Eok_sound c [] asg u a b hinv (by simpa [chkX] using h)
    | cap u =>
      unfold Ctx.recL
      simp only [chkX, Bool.and_eq_true, decide_eq_true_eq] at h
      exact wcheck_cap c asg u h.1 h.2
    | r2 u a b =>
      unfold Ctx.recL
      simp only [chkX, r2ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨hu, hn⟩, he⟩, ha⟩, hb⟩, hBa⟩, hBb⟩ := h
      exact wcheck_r2 c asg u hu hn (adm_nil c asg u a b (List.contains_iff_mem.1 he) ha hb hBa hBb)
    | full => unfold Ctx.recL; simpa [chkX] using h
    | fullD => unfold Ctx.recL; exact wD_sound c asg (by simpa [chkX] using h)
    | skip => simp [chkX] at h
    | node ch => simp [chkX] at h
  | cons a rest ih =>
    intro asg t hinv h
    cases t with
    | r2E u x y => exact r2Eok_sound c (a :: rest) asg u x y hinv (by simpa [chkX] using h)
    | node ch =>
      simp only [chkX, List.all_eq_true] at h
      unfold Ctx.recL
      rw [List.any_eq_false]
      intro la hla hc
      have h1 := h la hla
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcond, hrec⟩ := hc
      have hcond' : cond c a la asg = true := by
        simp only [cond, Bool.and_eq_true]; exact hcond
      obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
      rw [hcond'] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · rw [capAny_sound c rest _ hi h1] at hrec; exact absurd hrec (by decide)
      · rw [ih _ _ hi h1] at hrec; exact absurd hrec (by decide)
    | skip => simp [chkX] at h
    | cap _ => simp [chkX] at h
    | r2 _ _ _ => simp [chkX] at h
    | full => simp [chkX] at h
    | fullD => simp [chkX] at h

/-- combine step above the cut: every label is cond-excluded, cap-excluded or refuted -/
theorem recL_consX (c : Ctx) (a : Nat) (rest : List Nat) (asg : List (Nat × Nat)) (hinv : invB (a :: rest) asg = true)
    (h : ∀ la, la < 32 → cond c a la asg = false ∨ capAny c ((a, la) :: asg) = true ∨
      c.recL rest ((a, la) :: asg) = false) : c.recL (a :: rest) asg = false := by
  unfold Ctx.recL
  rw [List.any_eq_false]
  intro la hla hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcond, hrec⟩ := hc
  obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
  rcases h la (List.mem_range.1 hla) with h1 | h1 | h1
  · have : cond c a la asg = true := by simp only [cond, Bool.and_eq_true]; exact hcond
    rw [this] at h1; exact absurd h1 (by decide)
  · rw [capAny_sound c rest _ hi h1] at hrec; exact absurd hrec (by decide)
  · rw [h1] at hrec; exact absurd hrec (by decide)

theorem check43_of_certX (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (c : Ctx) (ord : List Nat) (t : GX)
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (hnd : invB ord [] = true) (ht : chkX c ord [] t = true) :
    check43 q cq F m = false := by
  unfold check43
  simp only [hc, ho]
  exact chkX_sound c ord [] t hnd ht

end K4D9U5
end
