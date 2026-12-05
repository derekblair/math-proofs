module

public import K4D9U6.UpSpec
public import K4D10M.SL

/-!
K4D9U6.UPathG — soundness item S3 (LEAN_PLAN rev 16; K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
From a U-path skeleton (UpSpec.USkel) and connector sets X with |X(x,y)| ≥ rB x y, greedy (Hall on sorted bounds) picks
distinct connectors avoiding any set A with |A| ≤ s; the expanded vertex list is a G-path of k distinct vertices from
uu v to uu u avoiding A. `c8_of_vchain`: 8 distinct vertices along a closed G-chain give a C8.
-/

@[expose] public section
namespace K4D9U6
open SimpleGraph K4D9C6 K4D10M

variable {V : Type*} [DecidableEq V]

/-- consecutive elements related -/
def vchain (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ vchain R (b :: l)

theorem vchain_append (R : V → V → Prop) : ∀ (l1 l2 : List V), vchain R l1 → vchain R l2 →
    (∀ x ∈ l1.getLast?, ∀ y ∈ l2.head?, R x y) → vchain R (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 _ h2 _; simpa using h2
  | cons a l ih =>
    intro l2 h1 h2 hj
    cases l with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons b l2' => exact ⟨hj a (by simp) b (by simp), h2⟩
    | cons b l' =>
      refine ⟨h1.1, ?_⟩
      have := ih l2 h1.2 h2 (fun x hx y hy => hj x (by simpa [List.getLast?_cons_cons] using hx) y hy)
      simpa using this

theorem c8_of_vchain (G : SimpleGraph V) (l : List V) (hl : l.length = 8) (hnd : l.Nodup) (hc : vchain G.Adj l)
    (hclose : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y) : cycleGraph 8 ⊑ G := by
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    obtain ⟨h01, h12, h23, h34, h45, h56, h67, -⟩ := hc
    exact c8_list G a0 a1 a2 a3 a4 a5 a6 a7 hnd h01 h12 h23 h34 h45 h56 h67 (hclose a7 (by simp) a0 (by simp))

/-- greedy system of distinct representatives on a bound-ordered list -/
theorem greedy (v0 : V) (X : Nat × Nat → Finset V) : ∀ (ps : List (Nat × Nat)) (A : Finset V), ps.Nodup →
    (∀ j (hj : j < ps.length), j + 1 + A.card ≤ (X ps[j]).card) →
    ∃ c : Nat × Nat → V, (∀ p ∈ ps, c p ∈ X p ∧ c p ∉ A) ∧ (∀ p ∈ ps, ∀ p' ∈ ps, c p = c p' → p = p') := by
  intro ps
  induction ps with
  | nil => intro A _ _; exact ⟨fun _ => v0, by simp, by simp⟩
  | cons p ps ih =>
    intro A hnd hb
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.1 hnd
    have h0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨x, hxX, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A) (t := X p) (by omega)
    obtain ⟨c', hc1, hc2⟩ := ih (insert x A) hnd' (by
      intro j hj
      have := hb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [Finset.card_insert_of_notMem hxA]; omega)
    refine ⟨fun r => if r = p then x else c' r, ?_, ?_⟩
    · intro r hr
      by_cases hrp : r = p
      · simp only [hrp, if_true]; exact ⟨hxX, hxA⟩
      · simp only [hrp, if_false]
        have hr' : r ∈ ps := by simpa [hrp] using hr
        have := hc1 r hr'
        exact ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩
    · intro r hr r' hr' he
      by_cases hrp : r = p <;> by_cases hrp' : r' = p
      · rw [hrp, hrp']
      · exfalso
        simp only [hrp, hrp', if_true, if_false] at he
        have hr2 : r' ∈ ps := by simpa [hrp'] using hr'
        exact (hc1 r' hr2).2 (he ▸ Finset.mem_insert_self _ _)
      · exfalso
        simp only [hrp, hrp', if_true, if_false] at he
        have hr2 : r ∈ ps := by simpa [hrp] using hr
        exact (hc1 r hr2).2 (he ▸ Finset.mem_insert_self _ _)
      · simp only [hrp, hrp', if_false] at he
        exact hc2 r (by simpa [hrp] using hr) r' (by simpa [hrp'] using hr') he

/-- connector pairs of a skeleton -/
def cpsOf (sq : List Nat) (st : List Bool) : List (Nat × Nat) := (((sq.zip sq.tail).zip st).filter (·.2)).map (·.1)

theorem cpsOf_cons (x y : Nat) (rest : List Nat) (b : Bool) (bs : List Bool) :
    cpsOf (x :: y :: rest) (b :: bs) = (if b then [(x, y)] else []) ++ cpsOf (y :: rest) bs := by
  cases b <;> simp [cpsOf, List.filter_cons]

theorem mem_cpsOf {sq : List Nat} {st : List Bool} {p : Nat × Nat} (h : p ∈ cpsOf sq st) : p.1 ∈ sq ∧ p.2 ∈ sq := by
  simp only [cpsOf, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨⟨a, b⟩, t⟩, ⟨hm, _⟩, rfl⟩ := h
  have h1 := (List.of_mem_zip hm).1
  have h2 := List.of_mem_zip h1
  exact ⟨h2.1, List.mem_of_mem_tail h2.2⟩

/-- the vertex list of a U-path: U-vertices, with the connector inserted at connector steps -/
def expand (uu : Nat → V) (c : Nat × Nat → V) : List Nat → List Bool → List V
  | [], _ => []
  | [x], _ => [uu x]
  | x :: _ :: _, [] => [uu x]
  | x :: y :: rest, b :: bs => (if b then [uu x, c (x, y)] else [uu x]) ++ expand uu c (y :: rest) bs

variable (uu : Nat → V) (c : Nat × Nat → V)

theorem expand_len : ∀ (sq : List Nat) (st : List Bool), st.length + 1 = sq.length →
    (expand uu c sq st).length = sq.length + (cpsOf sq st).length := by
  intro sq
  induction sq with
  | nil => intro st h; simp at h
  | cons x rest ih =>
    intro st h
    cases rest with
    | nil => cases st <;> simp_all [expand, cpsOf]
    | cons y rest' =>
      cases st with
      | nil => simp at h
      | cons b bs =>
        have := ih bs (by simpa using h)
        rw [expand, cpsOf_cons, List.length_append, this]
        cases b <;> simp <;> omega

theorem expand_head (x : Nat) (rest : List Nat) (st : List Bool) : (expand uu c (x :: rest) st).head? = some (uu x) := by
  cases rest with
  | nil => simp [expand]
  | cons y r =>
    cases st with
    | nil => simp [expand]
    | cons b bs => cases b <;> simp [expand]

theorem expand_last : ∀ (sq : List Nat) (st : List Bool), st.length + 1 = sq.length →
    (expand uu c sq st).getLast? = some (uu (sq.getLastD 0)) := by
  intro sq
  induction sq with
  | nil => intro st h; simp at h
  | cons x rest ih =>
    intro st h
    cases rest with
    | nil => simp [expand]
    | cons y rest' =>
      cases st with
      | nil => simp at h
      | cons b bs =>
        have := ih bs (by simpa using h)
        rw [expand, List.getLast?_append, this]
        simp [List.getLastD_cons]

theorem expand_mem : ∀ (sq : List Nat) (st : List Bool) (z : V), z ∈ expand uu c sq st →
    (∃ x ∈ sq, z = uu x) ∨ (∃ p ∈ cpsOf sq st, z = c p) := by
  intro sq
  induction sq with
  | nil => intro st z h; simp [expand] at h
  | cons x rest ih =>
    intro st z h
    cases rest with
    | nil => simp [expand] at h; exact Or.inl ⟨x, by simp, h⟩
    | cons y rest' =>
      cases st with
      | nil => simp [expand] at h; exact Or.inl ⟨x, by simp, h⟩
      | cons b bs =>
        rw [expand, List.mem_append] at h
        rw [cpsOf_cons]
        rcases h with h | h
        · cases b
          · simp at h; exact Or.inl ⟨x, by simp, h⟩
          · simp at h
            rcases h with h | h
            · exact Or.inl ⟨x, by simp, h⟩
            · exact Or.inr ⟨(x, y), by simp, h⟩
        · rcases ih bs z h with ⟨x', hx', e⟩ | ⟨p, hp, e⟩
          · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', e⟩
          · exact Or.inr ⟨p, by simp [hp], e⟩

theorem expand_chain (G : SimpleGraph V) : ∀ (sq : List Nat) (st : List Bool), st.length + 1 = sq.length →
    (∀ p ∈ (sq.zip sq.tail).zip st, p.2 = false → G.Adj (uu p.1.1) (uu p.1.2)) →
    (∀ p ∈ cpsOf sq st, G.Adj (uu p.1) (c p) ∧ G.Adj (c p) (uu p.2)) →
    vchain G.Adj (expand uu c sq st) := by
  intro sq
  induction sq with
  | nil => intro st _ _ _; simp [expand, vchain]
  | cons x rest ih =>
    intro st h he hc
    cases rest with
    | nil => simp [expand, vchain]
    | cons y rest' =>
      cases st with
      | nil => simp at h
      | cons b bs =>
        have ih' := ih bs (by simpa using h) (fun p hp hf => he p (by have h2 := hp; simp at h2 ⊢; exact Or.inr h2) hf)
          (fun p hp => hc p (by rw [cpsOf_cons]; simp [hp]))
        rw [expand]
        refine vchain_append _ _ _ ?_ ih' ?_
        · cases b
          · trivial
          · exact ⟨(hc (x, y) (by rw [cpsOf_cons]; simp)).1, trivial⟩
        · intro p hp r hr
          rw [expand_head] at hr
          simp only [Option.mem_def, Option.some.injEq] at hr
          subst hr
          cases b
          · simp at hp; subst hp; exact he ((x, y), false) (by simp) rfl
          · simp at hp; subst hp; exact (hc (x, y) (by rw [cpsOf_cons]; simp)).2

theorem expand_nodup : ∀ (sq : List Nat) (st : List Bool), st.length + 1 = sq.length → sq.Nodup →
    (∀ x ∈ sq, ∀ y ∈ sq, uu x = uu y → x = y) →
    (∀ p ∈ cpsOf sq st, ∀ x ∈ sq, c p ≠ uu x) →
    (∀ p ∈ cpsOf sq st, ∀ p' ∈ cpsOf sq st, c p = c p' → p = p') →
    (expand uu c sq st).Nodup := by
  intro sq
  induction sq with
  | nil => intro st _ _ _ _ _; simp [expand]
  | cons x rest ih =>
    intro st h hnd hu hcu hci
    cases rest with
    | nil => simp [expand]
    | cons y rest' =>
      cases st with
      | nil => simp at h
      | cons b bs =>
        obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
        have sub : ∀ p ∈ cpsOf (y :: rest') bs, p ∈ cpsOf (x :: y :: rest') (b :: bs) := by
          intro p hp; rw [cpsOf_cons]; simp [hp]
        have ih' := ih bs (by simpa using h) hnd'
          (fun a ha b' hb e => hu a (List.mem_cons_of_mem _ ha) b' (List.mem_cons_of_mem _ hb) e)
          (fun p hp a ha => hcu p (sub p hp) a (List.mem_cons_of_mem _ ha))
          (fun p hp p' hp' e => hci p (sub p hp) p' (sub p' hp') e)
        rw [expand, List.nodup_append]
        have hxy : (x, y) ∈ cpsOf (x :: y :: rest') (b :: bs) ∨ b = false := by
          cases b
          · exact Or.inr rfl
          · exact Or.inl (by rw [cpsOf_cons]; simp)
        refine ⟨?_, ih', ?_⟩
        · cases b
          · simp
          · simp only [if_true, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true]
            intro e
            exact hcu (x, y) (by rw [cpsOf_cons]; simp) x (by simp) e.symm
        · intro a ha z hz
          have hza := expand_mem uu c (y :: rest') bs z hz
          have hxa : a = uu x ∨ (b = true ∧ a = c (x, y)) := by
            cases b
            · simp at ha; exact Or.inl ha
            · simp at ha
              rcases ha with ha | ha
              · exact Or.inl ha
              · exact Or.inr ⟨rfl, ha⟩
          rintro rfl
          rcases hxa with e | ⟨hb, e⟩
          · rcases hza with ⟨x', hx', e'⟩ | ⟨p, hp, e'⟩
            · have := hu x (by simp) x' (List.mem_cons_of_mem _ hx') (e.symm.trans e')
              subst this; exact hx hx'
            · exact hcu p (sub p hp) x (by simp) (e'.symm.trans e)
          · subst hb
            have hm : (x, y) ∈ cpsOf (x :: y :: rest') (true :: bs) := by rw [cpsOf_cons]; simp
            rcases hza with ⟨x', hx', e'⟩ | ⟨p, hp, e'⟩
            · exact hcu (x, y) hm x' (List.mem_cons_of_mem _ hx') (e.symm.trans e')
            · have := hci (x, y) hm p (sub p hp) (e.symm.trans e')
              have h1 := (mem_cpsOf hp).1
              rw [← this] at h1
              exact hx h1

end K4D9U6
end
