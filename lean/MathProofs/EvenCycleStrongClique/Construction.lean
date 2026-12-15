import MathProofs.EvenCycleStrongClique.Cycle

/-! The complete bipartite core, its unique chord and two sets of private leaves. -/

namespace OneChordFamily
open Finset

abbrev Vert (k d : ℕ) := Fin d ⊕ (Fin (k - 1) ⊕ (Bool × Fin (d - k)))
abbrev A {k d : ℕ} (i : Fin d) : Vert k d := .inl i
abbrev B {k d : ℕ} (i : Fin (k - 1)) : Vert k d := .inr (.inl i)
abbrev L {k d : ℕ} (i : Bool) (p : Fin (d - k)) : Vert k d := .inr (.inr (i, p))

def hub {d : ℕ} (hd : 2 ≤ d) (p : Bool) : Fin d :=
  if p then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem hubs_ne {d : ℕ} (hd : 2 ≤ d) : hub hd false ≠ hub hd true := by
  intro h
  have e := congrArg Fin.val h
  simp [hub] at e

def Rel {k d : ℕ} (hd : 2 ≤ d) : Vert k d → Vert k d → Prop
  | .inl a, .inl b =>
      (a = hub hd false ∧ b = hub hd true) ∨ (a = hub hd true ∧ b = hub hd false)
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl a, .inr (.inr (p, _)) => a = hub hd p
  | .inr (.inr (p, _)), .inl a => a = hub hd p
  | .inr _, .inr _ => False

instance {k d : ℕ} (hd : 2 ≤ d) (u v : Vert k d) : Decidable (Rel hd u v) := by
  rcases u with a | (b | p) <;> rcases v with a' | (b' | p')
  all_goals unfold Rel; infer_instance

def graph (k d : ℕ) (hd : 2 ≤ d) : SimpleGraph (Vert k d) where
  Adj := Rel hd
  symm := ⟨by
    intro u v h
    rcases u with a | (b | p) <;> rcases v with a' | (b' | p')
    all_goals simp only [Rel] at *
    all_goals tauto⟩
  loopless := ⟨by
    intro u h
    rcases u with a | (b | p)
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hubs_ne hd (h0.symm.trans h1)
      · exact hubs_ne hd (h1.symm.trans h0)
    · exact h
    · exact h⟩

instance (k d : ℕ) (hd : 2 ≤ d) : DecidableRel (graph k d hd).Adj :=
  fun a b => inferInstanceAs (Decidable (Rel hd a b))

def sideB (k d : ℕ) : Finset (Vert k d) :=
  (univ : Finset (Fin (k - 1))).map ⟨B, fun _ _ e => Sum.inl.inj (Sum.inr.inj e)⟩

def inCore {k d : ℕ} : Vert k d → Prop
  | .inr (.inr _) => False
  | _ => True

/-- No simple cycle has the specified length 2k. Shorter even cycles may occur. -/
theorem no_cycle_two_mul (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ¬ ∃ x : Vert k d, ∃ p : (graph k d hd).Walk x x, p.IsCycle ∧ p.length = 2 * k := by
  refine OneChordCycle.free_of_one_chord (graph k d hd) k hk (sideB k d) (by simp [sideB])
    inCore ?_ (A (hub hd false)) (A (hub hd true)) ?_
  · intro x y z hx xy xz
    rcases x with i | (i | ⟨p, l⟩)
    · exact (hx trivial).elim
    · exact (hx trivial).elim
    · rcases y with a | (b | l) <;> rcases z with a' | (b' | l')
      all_goals simp [graph, Rel] at xy xz
      exact congrArg (A (k := k) (d := d)) (xy.trans xz.symm)
  · intro x y cx cy bx by' h
    rcases x with a | (b | p) <;> rcases y with a' | (b' | p')
    all_goals try { exact (bx (mem_map.mpr ⟨b, mem_univ _, rfl⟩)).elim }
    all_goals try { exact (by' (mem_map.mpr ⟨b', mem_univ _, rfl⟩)).elim }
    all_goals try { exact cx.elim }
    all_goals try { exact cy.elim }
    exact h.imp (fun h => ⟨congrArg (A (k := k) (d := d)) h.1, congrArg (A (k := k) (d := d)) h.2⟩)
      (fun h => ⟨congrArg (A (k := k) (d := d)) h.1, congrArg (A (k := k) (d := d)) h.2⟩)

abbrev EdgeLabels (k d : ℕ) := (Fin d × Fin (k - 1)) ⊕ (Unit ⊕ (Bool × Fin (d - k)))

def labelEdge {k d : ℕ} (hd : 2 ≤ d) : EdgeLabels k d → Sym2 (Vert k d)
  | .inl (a, b) => s(A a, B b)
  | .inr (.inl _) => s(A (hub hd false), A (hub hd true))
  | .inr (.inr (t, p)) => s(A (hub hd t), L t p)

theorem labels_injective {k d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (labelEdge (k := k) hd) := by
  intro a b h
  rcases a with ⟨i, j⟩ | (u | ⟨t, p⟩) <;> rcases b with ⟨i', j'⟩ | (u' | ⟨t', p'⟩)
  all_goals simp [labelEdge] at h ⊢
  all_goals try tauto

theorem label_is_edge {k d : ℕ} (hd : 2 ≤ d) (a : EdgeLabels k d) :
    labelEdge hd a ∈ (graph k d hd).edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  rcases a with ⟨i, j⟩ | (u | ⟨t, p⟩)
  · exact True.intro
  · exact Or.inl ⟨rfl, rfl⟩
  · rfl

/-- Every edge is one of the labelled base, chord or pendant edges, in either orientation. -/
theorem edge_has_label {k d : ℕ} (hd : 2 ≤ d) {e : Sym2 (Vert k d)}
    (he : e ∈ (graph k d hd).edgeFinset) : ∃ a, labelEdge hd a = e := by
  obtain ⟨x, y⟩ := e
  have h : Rel hd x y := SimpleGraph.mem_edgeFinset.mp he
  rcases x with i | (j | ⟨t, l⟩) <;> rcases y with a | (b | ⟨u, m⟩)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inr (.inl ()), rfl⟩
    · exact ⟨.inr (.inl ()), Sym2.eq_swap⟩
  · exact ⟨.inl (i, b), rfl⟩
  · change i = hub hd u at h
    subst i
    exact ⟨.inr (.inr (u, m)), rfl⟩
  · exact ⟨.inl (a, j), Sym2.eq_swap⟩
  · exact h.elim
  · exact h.elim
  · change a = hub hd t at h
    subst a
    exact ⟨.inr (.inr (t, l)), Sym2.eq_swap⟩
  · exact h.elim
  · exact h.elim

theorem card_edges {k d : ℕ} (hd : 2 ≤ d) :
    (graph k d hd).edgeFinset.card = d * (k - 1) + 1 + 2 * (d - k) := by
  let f : EdgeLabels k d ↪ Sym2 (Vert k d) := ⟨labelEdge hd, labels_injective hd⟩
  have eq : (graph k d hd).edgeFinset = univ.map f := by
    ext e
    rw [mem_map]
    constructor
    · intro he
      obtain ⟨a, ha⟩ := edge_has_label hd he
      exact ⟨a, mem_univ _, ha⟩
    · rintro ⟨a, _, rfl⟩
      exact label_is_edge hd a
  rw [eq, card_map, card_univ]
  simp [EdgeLabels, Nat.add_assoc]

theorem degree_cap {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (x : Vert k d) :
    (graph k d (hk.trans hkd)).degree x ≤ d := by
  classical
  let nd := hk.trans hkd
  let G := graph k d nd
  have nb (y z : Vert k d) : z ∈ G.neighborFinset y ↔ Rel nd y z :=
    G.mem_neighborFinset y z
  rcases x with x | (x | ⟨p, l⟩)
  · by_cases hx : ∃ t, x = hub nd t
    · obtain ⟨t, rfl⟩ := hx
      let ex : Finset (Vert k d) :=
        {A (hub nd (!t))} ∪ (univ : Finset (Fin (d - k))).map
          ⟨L t, fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2⟩
      have sub : G.neighborFinset (A (hub nd t)) ⊆ sideB k d ∪ ex := by
        intro y hy
        have e := (nb _ _).mp hy
        rcases y with a | (b | ⟨u, v⟩)
        · have eq : a = hub nd (!t) := by
            cases t <;> simp [Rel, hubs_ne nd, Ne.symm (hubs_ne nd)] at e ⊢ <;> tauto
          exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr (congrArg A eq)))
        · exact mem_union_left _ (mem_map.mpr ⟨b, mem_univ _, rfl⟩)
        · have et : t = u := by
            change hub nd t = hub nd u at e
            cases t <;> cases u <;> simp_all [hubs_ne nd, Ne.symm (hubs_ne nd)]
          subst u
          exact mem_union_right _ (mem_union_right _ (mem_map.mpr ⟨v, mem_univ _, rfl⟩))
      have up := (card_le_card sub).trans (card_union_le (sideB k d) ex)
      have exUp : ex.card ≤ 1 + (d - k) := by
        exact (card_union_le _ _).trans_eq (by simp)
      have base : (sideB k d).card = k - 1 := by simp [sideB]
      rw [base] at up
      change (G.neighborFinset (A (hub nd t))).card ≤ d
      omega
    · have sub : G.neighborFinset (A x) ⊆ sideB k d := by
        intro y hy
        have e := (nb _ _).mp hy
        rcases y with a | (b | ⟨u, v⟩)
        · exact (hx (e.elim (fun f => ⟨false, f.1⟩) (fun f => ⟨true, f.1⟩))).elim
        · exact mem_map.mpr ⟨b, mem_univ _, rfl⟩
        · exact (hx ⟨u, e⟩).elim
      have hh := card_le_card sub
      have base : (sideB k d).card = k - 1 := by simp [sideB]
      rw [base] at hh
      exact hh.trans (by omega)
  · let allA : Finset (Vert k d) :=
      (univ : Finset (Fin d)).map ⟨A, fun _ _ e => Sum.inl.inj e⟩
    have sub : G.neighborFinset (B x) ⊆ allA := by
      intro y hy
      have e := (nb _ _).mp hy
      rcases y with a | (b | p)
      · exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
      · exact e.elim
      · exact e.elim
    exact (card_le_card sub).trans_eq (by simp [allA])
  · have sub : G.neighborFinset (L p l) ⊆ ({A (hub nd p)} : Finset (Vert k d)) := by
      intro y hy
      have e := (nb _ _).mp hy
      rcases y with a | (b | p)
      · exact mem_singleton.mpr (congrArg A e)
      · exact e.elim
      · exact e.elim
    exact (card_le_card sub).trans (by simp; omega)

theorem degree_of_B {k d : ℕ} (hd : 2 ≤ d) (x : Fin (k - 1)) :
    (graph k d hd).degree (B x) = d := by
  let f : Fin d ↪ Vert k d := ⟨A, fun _ _ e => Sum.inl.inj e⟩
  let allA := (univ : Finset (Fin d)).map f
  have eq : (graph k d hd).neighborFinset (B x) = allA := by
    ext y
    rw [(graph k d hd).mem_neighborFinset, mem_map]
    rcases y with a | (b | p)
    · exact ⟨fun _ => ⟨a, mem_univ _, rfl⟩, fun _ => trivial⟩
    · refine ⟨fun h => h.elim, ?_⟩
      rintro ⟨i, _, e⟩
      cases e
    · refine ⟨fun h => h.elim, ?_⟩
      rintro ⟨i, _, e⟩
      cases e
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq]
  simp [allA]

def Close {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) : Prop :=
  a = c ∨ a = e ∨ b = c ∨ b = e ∨ Rel hd a c ∨ Rel hd a e ∨ Rel hd b c ∨ Rel hd b e

theorem close_left {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) :
    Close hd a b c e ↔ Close hd b a c e := by unfold Close; tauto

theorem close_right {k d : ℕ} (hd : 2 ≤ d) (a b c e : Vert k d) :
    Close hd a b c e ↔ Close hd a b e c := by unfold Close; tauto

theorem close_oriented {k d : ℕ} (hd : 2 ≤ d)
    (i j : Fin d) (x y : Vert k d)
    (l : Rel hd (A i) x) (r : Rel hd (A j) y) :
    Close hd (A i) x (A j) y := by
  rcases x with a | (b | ⟨t, p⟩) <;> rcases y with a' | (b' | ⟨u, q⟩)
  · rcases l with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Close]
  · simp [Close, Rel]
  · rcases l with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases u <;> simp [Rel, Close] at r ⊢
  · simp [Close, Rel]
  · simp [Close, Rel]
  · simp [Close, Rel]
  · rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases t <;> simp [Rel, Close] at l ⊢
  · simp [Close, Rel]
  · change i = hub hd t at l
    change j = hub hd u at r
    subst i
    subst j
    cases t <;> cases u <;> simp [Rel, Close]

theorem endpoint_A {k d : ℕ} (hd : 2 ≤ d) {a b : Vert k d} (h : Rel hd a b) :
    (∃ i, a = A i) ∨ (∃ j, b = A j) := by
  rcases a with i | a
  · exact Or.inl ⟨i, rfl⟩
  rcases b with j | b
  · exact Or.inr ⟨j, rfl⟩
  cases a <;> cases b <;> exact h.elim

theorem all_edges_strong {k d : ℕ} (hd : 2 ≤ d) {a b c e : Vert k d}
    (l : (graph k d hd).Adj a b) (r : (graph k d hd).Adj c e) :
    Close hd a b c e := by
  rcases endpoint_A hd l with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases endpoint_A hd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact close_oriented hd i j b e l r
  · exact (close_right hd _ _ _ _).mpr (close_oriented hd i j b c l r.symm)
  · exact (close_left hd _ _ _ _).mpr (close_oriented hd i j a e l.symm r)
  · exact (close_left hd _ _ _ _).mpr
      ((close_right hd _ _ _ _).mpr (close_oriented hd i j a c l.symm r.symm))

end OneChordFamily
