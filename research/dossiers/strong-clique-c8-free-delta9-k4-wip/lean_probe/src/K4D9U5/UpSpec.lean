module

public import K4D9U5.TabSpec

/-!
K4D9U5.UpSpec — soundness item S2 (LEAN_PLAN rev 16; K4D9U5 copy by nu3/mknu.py + hand patch nu3/patch_5/UpSpec.lean (badUp_skel for the witness-checked upEntries); native, Neon review pending). Core Lean only.
`badUpT F m v u k s = true` unpacks to an explicit U-path skeleton: distinct U-indices v = x₀, …, x_L = u, a step list
(false = U-edge, so the pair is not in F; true = outside connector), and an ordering of the connector pairs whose
r-bounds rB satisfy rB(pairᵢ) ≥ i + 1 + s (Hall by greedy, done with Mathlib in UPathG).
-/

@[expose] public section
namespace K4D9U5
open K4D9C5

theorem seqs_spec : ∀ (L : Nat) (used sq : List Nat), sq ∈ seqs L used →
    sq.length = L ∧ sq.Nodup ∧ ∀ x ∈ sq, x < 5 ∧ x ∉ used := by
  intro L
  induction L with
  | zero => intro used sq h; simp [seqs] at h; subst h; simp
  | succ L ih =>
    intro used sq h
    simp only [seqs, List.mem_flatMap, List.mem_range] at h
    obtain ⟨x, hx, hsq⟩ := h
    split at hsq
    · simp at hsq
    · rename_i hc
      simp only [List.mem_map] at hsq
      obtain ⟨t, ht, rfl⟩ := hsq
      obtain ⟨h1, h2, h3⟩ := ih (x :: used) t ht
      have hxu : x ∉ used := fun h => hc (List.contains_iff_mem.2 h)
      refine ⟨by simp [h1], List.nodup_cons.2 ⟨fun hm => ?_, h2⟩, ?_⟩
      · exact (h3 x hm).2 (List.mem_cons_self ..)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hx, hxu⟩
        · exact ⟨(h3 y hy).1, fun h => (h3 y hy).2 (List.mem_cons_of_mem _ h)⟩

theorem stepLists_len : ∀ (n : Nat) (st : List Bool), st ∈ stepLists n → st.length = n := by
  intro n
  induction n with
  | zero => intro st h; simp [stepLists] at h; subst h; rfl
  | succ n ih =>
    intro st h
    simp only [stepLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨s, hs, h | h⟩ := h <;> subst h <;> simp [ih s hs]

/-- the fold computing an upTab cell -/
theorem foldl_max_ge {α : Type} (P : α → Bool) (g : α → Nat) : ∀ (es : List α) (a t : Nat),
    t ≤ es.foldl (fun acc e => if P e then max acc (g e) else acc) a → t ≤ a ∨ ∃ e ∈ es, P e = true ∧ t ≤ g e := by
  intro es
  induction es with
  | nil => intro a t h; exact Or.inl h
  | cons e es ih =>
    intro a t h
    simp only [List.foldl_cons] at h
    rcases ih _ t h with h1 | ⟨e', he', hP, hg⟩
    · split at h1
      · rename_i hPe
        rcases Nat.le_total a (g e) with hle | hle
        · rw [Nat.max_eq_right hle] at h1; exact Or.inr ⟨e, List.mem_cons_self .., hPe, h1⟩
        · rw [Nat.max_eq_left hle] at h1; exact Or.inl h1
      · exact Or.inl h1
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hP, hg⟩

theorem slack1_go_le : ∀ (rs : List Nat) (i acc : Nat), slack1.go rs i acc ≤ acc := by
  intro rs
  induction rs with
  | nil => intro i acc; simp [slack1.go]
  | cons r rest ih =>
    intro i acc
    simp only [slack1.go]
    split
    · omega
    · exact Nat.le_trans (ih _ _) (Nat.min_le_left _ _)

theorem slack1_go_ge : ∀ (rs : List Nat) (i acc t : Nat), 1 ≤ t → t ≤ slack1.go rs i acc →
    ∀ j (hj : j < rs.length), i + j + t ≤ rs[j] := by
  intro rs
  induction rs with
  | nil => intro i acc t _ _ j hj; simp at hj
  | cons r rest ih =>
    intro i acc t ht h j hj
    simp only [slack1.go] at h
    split at h
    · omega
    · rename_i hr
      have hle := Nat.le_trans h (slack1_go_le rest (i + 1) _)
      have hmin := Nat.le_trans hle (Nat.min_le_right _ _)
      cases j with
      | zero => simp; omega
      | succ j =>
        have := ih (i + 1) _ t ht h j (by simpa using hj)
        simp only [List.getElem_cons_succ]; omega

theorem slack1_ge (rs : List Nat) (s : Nat) (h : s + 1 ≤ slack1 rs) : ∀ j (hj : j < rs.length), j + 1 + s ≤ rs[j] := by
  intro j hj
  have := slack1_go_ge rs 0 100 (s + 1) (by omega) h j hj
  omega

/-- insertion by key, mirroring insertS -/
def insBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insBy key x ys

def sortBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insBy key x (sortBy key xs)

theorem map_insBy {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (insBy key x l).map key = insertS (key x) (l.map key) := by
  intro l
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insBy, List.map_cons, insertS]
    split <;> simp [ih]

theorem map_sortBy {α : Type} (key : α → Nat) : ∀ l : List α, (sortBy key l).map key = sortN (l.map key) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sortBy, map_insBy, ih, List.map_cons, sortN]

theorem insBy_perm {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (insBy key x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (key : α → Nat) : ∀ l : List α, (sortBy key l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insBy_perm key x _).trans (List.Perm.cons x ih)

theorem nodupB_spec : ∀ (l : List Nat), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodupB_spec xs h.2⟩
    have := List.contains_iff_mem.2 hx
    rw [h.1] at this; exact absurd this (by decide)

/-- the explicit U-path skeleton behind a `badUpT` entry -/
structure USkel (F : List (Nat × Nat)) (m : List Nat) (v u k s : Nat) where
  sq : List Nat
  st : List Bool
  hlen : st.length + 1 = sq.length
  hnd : sq.Nodup
  hlt : ∀ x ∈ sq, x < 5
  hhead : sq.headD 0 = v
  hlast : sq.getLastD 0 = u
  hne : sq ≠ []
  hedge : ∀ p ∈ (sq.zip sq.tail).zip st, p.2 = false → isF F p.1.1 p.1.2 = false
  ord : List (Nat × Nat)
  hperm : ord.Perm (((sq.zip sq.tail).zip st).filter (·.2) |>.map (·.1))
  hbound : ∀ j (hj : j < ord.length), j + 1 + s ≤ rB F m ord[j].1 ord[j].2
  hk : k = sq.length + ord.length

theorem badUp_skel (F : List (Nat × Nat)) (m : List Nat) (v u k s : Nat) (h : badUpT F m v u k s = true) :
    Nonempty (USkel F m v u k s) := by
  simp only [badUpT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk1, hge⟩ := h
  have hv : v < 5 := by
    apply Decidable.byContradiction; intro hv
    simp [getN3, upTab, List.getD_eq_getElem?_getD, hv] at hge
  have hu : u < 5 := by
    apply Decidable.byContradiction; intro hu
    simp [getN3, upTab, List.getD_eq_getElem?_getD, hv, hu] at hge
  have hk : k < 9 := by
    apply Decidable.byContradiction; intro hk
    simp [getN3, upTab, List.getD_eq_getElem?_getD, hv, hu, hk] at hge
  simp only [getN3, upTab] at hge
  rw [getD_map_range _ _ _ _ hv, getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hk] at hge
  rcases foldl_max_ge _ _ _ 0 (s + 1) hge with h0 | ⟨e, he, hP, hg⟩
  · omega
  · simp only [Bool.and_eq_true, beq_iff_eq] at hP
    obtain ⟨⟨h1, h2⟩, h3⟩ := hP
    simp only [upEntries, List.mem_filterMap] at he
    obtain ⟨⟨sq, st⟩, -, hsome⟩ := he
    dsimp only at hsome
    split at hsome
    · simp at hsome
    · rename_i hval
      have hb : (sq != [] && nodupB sq && sq.all (fun x => decide (x < 5)) && st.length + 1 == sq.length) = true := by
        cases h : (sq != [] && nodupB sq && sq.all (fun x => decide (x < 5)) && st.length + 1 == sq.length)
        · rw [h] at hval; exact absurd rfl hval
        · rfl
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨hne0, hnd0⟩, hlt0⟩, hlen0⟩ := hb
      split at hsome
      · simp at hsome
      · rename_i hnoF
        try dsimp only at hsome
        split at hsome
        · simp at hsome
        · rename_i hs0
          simp only [Option.some.injEq] at hsome
          subst hsome
          have snd := nodupB_spec sq hnd0
          let key : Nat × Nat → Nat := fun p => rB F m p.1 p.2
          let cps := (((sq.zip sq.tail).zip st).filter (·.2)).map (·.1)
          have hmap : (sortBy key cps).map key = sortN ((((sq.zip sq.tail).zip st).filter (·.2)).map
              fun p => rB F m p.1.1 p.1.2) := by
            rw [map_sortBy]; simp [cps, key, List.map_map, Function.comp_def]
          refine ⟨{
            sq := sq
            st := st
            hlen := hlen0
            hnd := snd
            hlt := hlt0
            hhead := h1
            hlast := h2
            hne := hne0
            hedge := ?_
            ord := sortBy key cps
            hperm := sortBy_perm key cps
            hbound := ?_
            hk := ?_ }⟩
          · intro p hp hf
            have hn : ∀ x y, ((x, y), false) ∈ (sq.zip sq.tail).zip st → isF F x y = false := by simpa using hnoF
            obtain ⟨⟨x, y⟩, b⟩ := p
            simp only at hf; subst hf
            exact hn x y hp
          · intro j hj
            have hj' : j < (sortN ((((sq.zip sq.tail).zip st).filter (·.2)).map fun p => rB F m p.1.1 p.1.2)).length := by
              rw [← hmap]; simpa using hj
            have := slack1_ge _ s hg j hj'
            have e2 := congrArg (fun l => l[j]?) hmap
            simp only [List.getElem?_map] at e2
            rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at e2
            simp only [Option.map_some, Option.some.injEq] at e2
            rw [← e2] at this; exact this
          · have hl := congrArg List.length hmap
            simp only [List.length_map] at hl
            dsimp only at h3
            omega

end K4D9U5
end
