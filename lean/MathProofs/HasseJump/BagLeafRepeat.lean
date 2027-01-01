import MathProofs.HasseJump.BagLeafTable

/-! # All positive repetitions at nonterminal positions

One extra copy places a unary position above an existing expansion.
An empty tip represents the unused child. Each iteration keeps all
previous rows. The ternary bound applies to the entire union, so one
common finite budget works independently at every position.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {Z A C : Area n} {k i : ℕ}
  {s t u : Target n}

inductive Expansion : Target n → Target n → Prop where
  | tip (C : Area n) (i : ℕ) : Expansion (.tip C i) (.tip C i)
  | fork {C : Area n} {i : ℕ} {s t a b : Target n} : Expansion s a → Expansion t b →
      Expansion (.fork C i s t) (.fork C i a b)
  | more {C : Area n} {i : ℕ} {s t a : Target n} : Expansion (.fork C i s t) a →
      Expansion (.fork C i s t) (.fork C i a (.tip ∅ 0))

abbrev Rows (n : ℕ) := Finset (Row n)

def mergeRows (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ)
    (C : Area n) (i : ℕ) (L R : Rows n) : Rows n :=
  (choices Z A k C i).biUnion fun B => L.biUnion fun a => R.biUnion (combine G Z B a)

def extend (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) (C : Area n) (i : ℕ)
    (L : Rows n) : Rows n :=
  mergeRows G Z A k C i L (table G Z A k (.tip ∅ 0))

def rounds (step : Rows n → Rows n) (start : Rows n) : ℕ → Rows n
  | 0 => start
  | j+1 => let R := rounds step start j; R ∪ step R

theorem rounds_start (step : Rows n → Rows n) (start : Rows n) (j : ℕ) :
    start ⊆ rounds step start j := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact ih.trans subset_union_left

theorem rounds_closed {step : Rows n → Rows n} {start : Rows n} {N : ℕ}
    (bound : (rounds step start (N+1)).card ≤ N) :
    step (rounds step start N) ⊆ rounds step start N := by
  have grows (j) (miss : ¬ step (rounds step start j) ⊆ rounds step start j) :
      j < (rounds step start (j+1)).card := by
    induction j with
    | zero =>
      exact (Nat.zero_le _).trans_lt (card_lt_card
        (show rounds step start 0 ⊂ rounds step start 1 from
          ⟨subset_union_left,fun h => miss (subset_union_right.trans h)⟩))
    | succ j ih =>
      have prev : ¬ step (rounds step start j) ⊆ rounds step start j := by
        intro sub
        have eq : rounds step start (j+1) = rounds step start j := by
          rw [rounds,union_eq_left.mpr sub]
        rw [eq] at miss
        exact miss sub
      exact (Nat.succ_le_of_lt (ih prev)).trans_lt
        (card_lt_card ⟨subset_union_left,fun h => miss (subset_union_right.trans h)⟩)
  by_contra miss
  exact (Nat.not_le.mpr (grows N miss)) bound

def expanded (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) : Target n → Rows n
  | .tip C i => table G Z A k (.tip C i)
  | .fork C i s t =>
    let start := mergeRows G Z A k C i (expanded G Z A k s) (expanded G Z A k t)
    rounds (extend G Z A k C i) start (3^Z.card)

def Sound (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) (s : Target n) (L : Rows n) :=
  ∀ v ∈ L, ∃ a, Expansion s a ∧ v ∈ table G Z A k a

variable {L R : Rows n}

theorem Sound.card (sym : ∀ x y, G x y = G y x) (h : Sound G Z A k s L) :
    L.card ≤ 3^Z.card := by
  rw [← card_colours]
  let f := fun v : Row n => (v.1, v.1 ∪ v.2)
  refine (card_le_card (show L ⊆ (colours Z).image f from ?_)).trans card_image_le
  intro v hv
  obtain ⟨a,_,m⟩ := h v hv
  obtain ⟨g,_,valid,rfl⟩ := (mem_table sym a v).mp m
  exact mem_image.mpr ⟨(g.bag,g.names \ g.bag),mem_colours.mpr
    ⟨g.bag_subset_names.trans valid.1,fun _ p => mem_sdiff.mpr
      ⟨valid.1 (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩⟩,
    Prod.ext rfl (union_sdiff_of_subset g.bag_subset_names)⟩

theorem Sound.fork (l : Sound G Z A k s L) (r : Sound G Z A k t R) (C : Area n) (i : ℕ) :
    Sound G Z A k (.fork C i s t) (mergeRows G Z A k C i L R) := by
  intro v m
  simp only [mergeRows,mem_biUnion] at m
  obtain ⟨B,h,x,hx,y,hy,out⟩ := m
  obtain ⟨a,ea,ma⟩ := l x hx
  obtain ⟨b,eb,mb⟩ := r y hy
  refine ⟨_,.fork ea eb,?_⟩
  simp only [table,mem_biUnion]
  exact ⟨B,h,x,ma,y,mb,out⟩

theorem Sound.rounds (h : Sound G Z A k (.fork C i s t) L) (j : ℕ) :
    Sound G Z A k (.fork C i s t) (Leaf.rounds (extend G Z A k C i) L j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro v m
    rcases mem_union.mp m with old | new
    · exact ih v old
    simp only [extend,mergeRows,mem_biUnion] at new
    obtain ⟨B,hb,x,hx,y,hy,out⟩ := new
    obtain ⟨a,ea,ma⟩ := ih x hx
    refine ⟨_,.more ea,?_⟩
    rw [table]
    exact mem_biUnion.mpr ⟨B,hb,mem_biUnion.mpr ⟨x,ma,mem_biUnion.mpr ⟨y,hy,out⟩⟩⟩

theorem expanded_sound (s : Target n) : Sound G Z A k s (expanded G Z A k s) := by
  induction s with
  | tip C i => exact fun _ h => ⟨_,.tip C i,h⟩
  | fork C i s t il ir => exact (il.fork ir C i).rounds _

theorem merge_mono {L' R' : Rows n} (l : L ⊆ L') (r : R ⊆ R') :
    mergeRows G Z A k C i L R ⊆ mergeRows G Z A k C i L' R' := by
  intro v h
  simp only [mergeRows,mem_biUnion] at h ⊢
  obtain ⟨B,hb,x,hx,y,hy,out⟩ := h
  exact ⟨B,hb,x,l hx,y,r hy,out⟩

theorem Expansion.complete (sym : ∀ x y, G x y = G y x) (h : Expansion s u) :
    table G Z A k u ⊆ expanded G Z A k s := by
  induction h with
  | tip => exact subset_rfl
  | @fork C i s t a b _ _ il ir =>
    rw [expanded,table]
    exact (merge_mono (C := C) (i := i) (G := G) (Z := Z) (A := A) (k := k) il ir).trans
      (rounds_start _ _ _)
  | @more C i s t a _ ih =>
    have start := (expanded_sound (G := G) (Z := Z) (A := A) (k := k) s).fork
      (expanded_sound t) C i
    have closed := rounds_closed ((start.rounds (3^Z.card+1)).card sym)
    rw [table]
    exact (merge_mono (C := C) (i := i) (G := G) (Z := Z) (A := A) (k := k)
      ih (subset_refl (table G Z A k (.tip ∅ 0)))).trans closed

def feasible (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) (s : Target n) :=
  decide (∃ v ∈ expanded G Z A k s, v.2 = Z)

theorem feasible_iff (sym : ∀ x y, G x y = G y x) :
    feasible G Z A k s = true ↔
      ∃ u, Expansion s u ∧ ∃ g, Fits Z A k u g ∧ g.Linked ∧ g.names = Z ∧ g.Covers G := by
  simp only [feasible,decide_eq_true_eq]
  constructor
  · rintro ⟨v,m,all⟩
    obtain ⟨a,e,hit⟩ := expanded_sound s v m
    exact ⟨a,e,(accepts_iff sym a).mp (decide_eq_true ⟨v,hit,all⟩)⟩
  rintro ⟨a,e,fit⟩
  have pass := (accepts_iff sym a).mpr fit
  rw [accepts,decide_eq_true_eq] at pass
  obtain ⟨v,hit,all⟩ := pass
  exact ⟨v,e.complete sym hit,all⟩

end HasseJump.Frontier.Detour.Leaf
