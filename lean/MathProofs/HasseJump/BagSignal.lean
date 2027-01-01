import MathProofs.HasseJump.BagCheck

/-! # Three bits per subtree for running intersection

Fix a vertex. The bits record membership at the root, occurrence
anywhere, and connectedness allowing absence. At a parent containing
the vertex, every occupied child must contain it at its root. At a
parent missing the vertex, at most one child may be occupied.
-/

namespace HasseJump.Frontier.BagTree

abbrev Signal := Bool × Bool × Bool

def tipSignal (b : Bool) : Signal := (b,b,true)

def joinSignal (b : Bool) (l r : Signal) : Signal :=
  (b,(b || l.2.1) || r.2.1,
    (l.2.2 && r.2.2) &&
      (bif b then ((!l.2.1 || l.1) && (!r.2.1 || r.1)) else !(l.2.1 && r.2.1)))

variable {V : Type}

def signal [DecidableEq V] (x : V) : BagTree V → Signal
  | .tip b => tipSignal (decide (x ∈ b))
  | .fork b l r => joinSignal (decide (x ∈ b)) (signal x l) (signal x r)

def connected (s : Signal) : Bool := s.2.1 && s.2.2

private def Occurs (T : BagTree V) (x : V) : Prop := ∃ q, x ∈ T.look q

private def Coherent (T : BagTree V) (x : V) : Prop := Occurs T x → ∃ p, Home T x p

section

variable {b : List V} {l r T C D : BagTree V} {x : V}

private theorem occurs_tip : Occurs (.tip b) x ↔ x ∈ b := by
  refine ⟨?_,fun h => ⟨[],h⟩⟩
  rintro ⟨(_ | ⟨a,q⟩),h⟩
  · exact h
  · exact False.elim (List.not_mem_nil h)

private theorem occurs_fork :
    Occurs (.fork b l r) x ↔ (x ∈ b ∨ Occurs l x) ∨ Occurs r x := by
  constructor
  · rintro ⟨(_ | ⟨a,q⟩),h⟩
    · exact .inl (.inl h)
    cases a
    · exact .inl (.inr ⟨q,h⟩)
    · exact .inr ⟨q,h⟩
  · rintro ((h | ⟨q,h⟩) | ⟨q,h⟩)
    · exact ⟨[],h⟩
    · exact ⟨false :: q,h⟩
    · exact ⟨true :: q,h⟩

private theorem prepend {a : Bool} {u v : Path} (h : u <+: v) : a :: u <+: a :: v := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,congrArg (List.cons a) e⟩

private theorem peel {a c : Bool} {u v : Path} (h : a :: u <+: c :: v) :
    a = c ∧ u <+: v := by
  obtain ⟨t,e⟩ := h
  have eq : a :: (u ++ t) = c :: v := e
  exact ⟨(List.cons.inj eq).1,t,(List.cons.inj eq).2⟩

/-- Restrict a root home to any occupied child. -/
private theorem rootChild {a : Bool} (h : Home T x [])
    (atChild : ∀ q, T.look (a :: q) = C.look q) (seen : Occurs C x) : Home C x [] := by
  have down (q : Path) (hq : x ∈ C.look q) (u : Path) (hu : u <+: q) : x ∈ C.look u := by
    rw [← atChild] at hq ⊢
    exact h.between (a :: q) hq (a :: u) ⟨_,rfl⟩ (prepend hu)
  obtain ⟨q,hq⟩ := seen
  exact ⟨down q hq [] ⟨q,rfl⟩,fun v _ => ⟨v,rfl⟩,fun v hv u _ hu => down v hv u hu⟩

/-- Below an unoccupied root, the first edge of the home path is
forced by any occurrence. Deleting it gives a home in that child. -/
private theorem soleChild {a c : Bool} (ne : a ≠ c)
    (atChild : ∀ q, T.look (a :: q) = C.look q)
    (atOther : ∀ q, T.look (c :: q) = D.look q)
    (h : Coherent T x) (away : x ∉ T.look []) (seen : Occurs C x) :
    (∃ p, Home C x p) ∧ ¬ Occurs D x := by
  obtain ⟨q,hq⟩ := seen
  rw [← atChild] at hq
  obtain ⟨p,hp⟩ := h ⟨a :: q,hq⟩
  cases p with
  | nil => exact (away hp.here).elim
  | cons d p =>
    have e := (peel (hp.above _ hq)).1
    subst d
    refine ⟨⟨p,?_,?_,?_⟩,?_⟩
    · rw [← atChild]
      exact hp.here
    · intro v hv
      rw [← atChild] at hv
      exact (peel (hp.above _ hv)).2
    · intro v hv u pu uv
      rw [← atChild] at hv ⊢
      exact hp.between (a :: v) hv (a :: u) (prepend pu) (prepend uv)
    · rintro ⟨v,hv⟩
      rw [← atOther] at hv
      exact ne (peel (hp.above _ hv)).1

private theorem coherent_fork :
    Coherent (.fork b l r) x ↔
      (Coherent l x ∧ Coherent r x) ∧
      (x ∈ b → (Occurs l x → x ∈ l.look []) ∧ (Occurs r x → x ∈ r.look [])) ∧
      (x ∉ b → ¬ (Occurs l x ∧ Occurs r x)) := by
  constructor
  · intro h
    by_cases here : x ∈ b
    · obtain ⟨_,p⟩ := h ⟨[],here⟩
      have root := p.root here
      have left := rootChild (C := l) (a := false) root (fun _ => rfl)
      have right := rootChild (C := r) (a := true) root (fun _ => rfl)
      exact ⟨⟨fun u => ⟨[],left u⟩,fun v => ⟨[],right v⟩⟩,
        fun _ => ⟨fun u => (left u).here,fun v => (right v).here⟩,fun no => (no here).elim⟩
    · have left := soleChild (T := .fork b l r) (C := l) (D := r) (a := false) (c := true)
        (by decide) (fun _ => rfl) (fun _ => rfl) h here
      have right := soleChild (T := .fork b l r) (C := r) (D := l) (a := true) (c := false)
        (by decide) (fun _ => rfl) (fun _ => rfl) h here
      exact ⟨⟨fun u => (left u).1,fun v => (right v).1⟩,
        fun yes => (here yes).elim,fun _ both => (left both.1).2 both.2⟩
  · rintro ⟨⟨cl,cr⟩,yes,no⟩ seen
    by_cases here : x ∈ b
    · refine ⟨[],home_join here ?_ ?_⟩
      · intro q hq
        obtain ⟨_,p⟩ := cl ⟨q,hq⟩
        exact p.root ((yes here).1 ⟨q,hq⟩)
      · intro q hq
        obtain ⟨_,p⟩ := cr ⟨q,hq⟩
        exact p.root ((yes here).2 ⟨q,hq⟩)
    rcases occurs_fork.mp seen with (hb | hl) | hr
    · exact (here hb).elim
    · obtain ⟨p,hp⟩ := cl hl
      refine ⟨false :: p,home_child hp (fun _ => rfl) ?_⟩
      rintro (_ | ⟨a,q⟩) hq
      · exact (here hq).elim
      cases a
      · exact ⟨q,rfl⟩
      · exact (no here ⟨hl,q,hq⟩).elim
    · obtain ⟨p,hp⟩ := cr hr
      refine ⟨true :: p,home_child hp (fun _ => rfl) ?_⟩
      rintro (_ | ⟨a,q⟩) hq
      · exact (here hq).elim
      cases a
      · exact (no here ⟨⟨q,hq⟩,hr⟩).elim
      · exact ⟨q,rfl⟩

end

private theorem join_test (b : Bool) (l r : Signal) :
    (joinSignal b l r).2.2 = true ↔
      (l.2.2 = true ∧ r.2.2 = true) ∧
      (b = true → (l.2.1 = true → l.1 = true) ∧ (r.2.1 = true → r.1 = true)) ∧
      (¬ b = true → ¬ (l.2.1 = true ∧ r.2.1 = true)) := by
  have bridge : ∀ a u v i j : Bool,
      (bif a then ((!u || i) && (!v || j)) else !(u && v)) = true ↔
        (a = true → (u = true → i = true) ∧ (v = true → j = true)) ∧
        (¬ a = true → ¬ (u = true ∧ v = true)) := by
    intro a u v i j
    cases a <;> cases u <;> cases v <;> cases i <;> cases j <;> decide
  simp only [joinSignal,Bool.and_eq_true,bridge]

variable [DecidableEq V] (x : V) (T : BagTree V)

private theorem signal_root : (signal x T).1 = true ↔ x ∈ T.look [] := by
  cases T <;> exact decide_eq_true_iff

private theorem signal_occurs : (signal x T).2.1 = true ↔ Occurs T x := by
  induction T with
  | tip b => rw [occurs_tip]; exact decide_eq_true_iff
  | fork b l r il ir =>
    simp only [signal,joinSignal,Bool.or_eq_true,decide_eq_true_eq,il,ir,occurs_fork]

private theorem signal_coherent : (signal x T).2.2 = true ↔ Coherent T x := by
  induction T with
  | tip b =>
    exact ⟨fun _ seen => ⟨[],home_tip (occurs_tip.mp seen)⟩,fun _ => rfl⟩
  | fork b l r il ir =>
    simp only [signal,join_test,decide_eq_true_eq,signal_root,signal_occurs,il,ir,coherent_fork]

/-- Requiring occurrence at the end also checks vertex coverage. -/
theorem connected_iff : connected (signal x T) = true ↔ ∃ p, Home T x p := by
  rw [connected,Bool.and_eq_true,signal_occurs,signal_coherent]
  refine ⟨fun h => h.2 h.1,?_⟩
  rintro ⟨p,h⟩
  exact ⟨⟨p,h.here⟩,fun _ => ⟨p,h⟩⟩

end HasseJump.Frontier.BagTree
