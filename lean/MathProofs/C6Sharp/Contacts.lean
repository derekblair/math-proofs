import MathProofs.C6Sharp.Charts
import MathProofs.C6Sharp.Incidence

/-! Exterior contact masks, their possible ports and exclusions from six-cycles. -/

open Finset

open scoped BigOperators
namespace C6Skeleton.Ports

variable {k : ℕ}

def pairEnd (q : Fin k) (side : Bool) : Fin (2*k) :=
  ⟨2*q.val+side.toNat, by have := q.isLt; cases side <;> simp [Bool.toNat]; omega⟩

def rootHits (g : Graph) (a : Fin (2*k)) (q : Fin k) : Bool :=
  a == pairEnd q false || a == pairEnd q true ||
    adj g a.val (pairEnd q false).val || adj g a.val (pairEnd q true).val

def ChosenContact (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool)
    (u : Fin (2*k)) : Prop :=
  u = a ∨ ∃ q : Fin k, rootHits g a q = false ∧ u = pairEnd q (pick q)

instance (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool) (u : Fin (2*k)) :
    Decidable (ChosenContact g a pick u) := by unfold ChosenContact; infer_instance

structure ContactPath (k : ℕ) where
  left : Fin (2*k)
  right : Fin (2*k)
  cycle : Nat

def oneOutsideGraph (g : Graph) (a b : Fin (2*k)) : Graph :=
  addEdge (addEdge (g ++ [0]) ((2*k),a.val)) ((2*k),b.val)

def pathCheck (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool)
    (p : ContactPath k) : Bool :=
  decide (ChosenContact g a pick p.left) &&
  decide (ChosenContact g a pick p.right) &&
  cycleWitness (oneOutsideGraph g p.left p.right) p.cycle

def PortHull (g : Graph) (weights : Nat) (paths : List (ContactPath k)) : Prop :=
  ∀ a : Fin (2*k), weights.testBit a.val = false →
    ∀ pick : Fin k → Bool, paths.any (pathCheck g a pick) = true

instance (g : Graph) (weights : Nat) (paths : List (ContactPath k)) :
    Decidable (PortHull g weights paths) := by unfold PortHull; infer_instance

def OutsideZero (g : Graph) : Prop :=
  ∀ i j : Fin (2*k+1), i.val = (2*k) ∨ j.val = (2*k) → adj (g ++ [0]) i.val j.val = false

instance (g : Graph) : Decidable (OutsideZero (k := k) g) := by unfold OutsideZero; infer_instance

theorem obstruction_gives_cycle {V : Type*} {G : SimpleGraph V}
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (len : g.length = (2*k))
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g) (a b : Fin (2*k))
    (ha : G.Adj x (c a)) (hb : G.Adj x (c b))
    (w : Nat) (test : cycleWitness (oneOutsideGraph g a b) w = true) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6 := by
  let lab (i : Nat) : V := if h : i < (2*k) then c ⟨i,h⟩ else x
  have inj : InjectiveOnPrefix lab (2*k+1) := by
    intro i j hi hj e
    by_cases pi : i < (2*k) <;> by_cases pj : j < (2*k)
    · simp only [lab, dite_eq_left pi, dite_eq_left pj] at e
      exact congrArg Fin.val (c.injective e)
    · simp only [lab, dite_eq_left pi, dite_eq_right pj] at e
      exact (hx ⟨i,pi⟩ e.symm).elim
    · simp only [lab, dite_eq_right pi, dite_eq_left pj] at e
      exact (hx ⟨j,pj⟩ e).elim
    · omega
  have base : AmbientBits G lab (2*k+1) (g ++ [0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < (2*k) <;> by_cases pj : j < (2*k)
    · have hp : i < g.length := by simpa [len] using pi
      have iq : i < (g ++ [0]).length := by simp [len]; omega
      have row : (g ++ [0])[i]! = g[i]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem iq,
          List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_append_left hp]
      have old : adj g i j = true := by simpa only [adj, row] using e
      simpa only [lab, dite_eq_left pi, dite_eq_left pj] using (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inr (by change j=(2*k); omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=(2*k); omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=(2*k); omega))
        rw [h] at e
        contradiction)
  have qa : G.Adj (lab (2*k)) (lab a.val) := by simpa [lab, a.isLt] using ha
  have qb : G.Adj (lab (2*k)) (lab b.val) := by simpa [lab, b.isLt] using hb
  have both : AmbientBits G lab (2*k+1) (oneOutsideGraph g a b) :=
    (base.extend ((2*k),a.val) qa).extend ((2*k),b.val) qb
  have N := both.1
  let la : Fin (oneOutsideGraph g a b).length ↪ V :=
    ⟨fun i => lab i.val, by
      intro a b he
      exact Fin.ext (inj _ _ (by simpa [N] using a.isLt) (by simpa [N] using b.isLt) he)⟩
  exact witness_ambient G la
    (fun i j e => both.2 _ _ (by simpa [N] using i.isLt) (by simpa [N] using j.isLt) e) test

theorem port_must_be_weighted {V : Type*} {G H : SimpleGraph V}
    {g : Graph} (weights : Nat) (paths : List (ContactPath k))
    (hull : PortHull g weights paths) (zero : OutsideZero (k := k) g) (len : g.length = (2*k))
    (c : Fin (2*k) ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (a : Fin (2*k)) (ha : H.Adj (c a) x) :
    weights.testBit a.val = true := by
  classical
  by_contra hn
  have hbit : weights.testBit a.val = false := by
    cases e : weights.testBit a.val <;> simp_all
  have missing (q : Fin k) (hm : rootHits g a q = false) :
      G.Adj x (c (pairEnd q false)) ∨ G.Adj x (c (pairEnd q true)) := by
    have e1 : a ≠ pairEnd q false := by intro e; simp [rootHits, e] at hm
    have e2 : a ≠ pairEnd q true := by intro e; simp [rootHits, e] at hm
    have p1 : ¬ G.Adj (c a) (c (pairEnd q false)) := by
      intro e
      have v := (amb _ _).2 e
      simp [rootHits, v] at hm
    have p2 : ¬ G.Adj (c a) (c (pairEnd q true)) := by
      intro e
      have v := (amb _ _).2 e
      simp [rootHits, v] at hm
    rcases strong ha (hpair q) with e | e | e | e | e | e | e | e
    · exact (e1 (c.injective e)).elim
    · exact (e2 (c.injective e)).elim
    · exact (hx _ e).elim
    · exact (hx _ e).elim
    · exact (p1 e).elim
    · exact (p2 e).elim
    · exact Or.inl e
    · exact Or.inr e
  let pick (q : Fin k) : Bool := if G.Adj x (c (pairEnd q false)) then false else true
  have chosen (u : Fin (2*k)) (hu : ChosenContact g a pick u) : G.Adj x (c u) := by
    rcases hu with rfl | ⟨q,hm,rfl⟩
    · exact (sub ha).symm
    · by_cases p : G.Adj x (c (pairEnd q false))
      · simp [pick,p]
      · have qq := (missing q hm).resolve_left p
        simpa [pick,p] using qq
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (hull a hbit pick)
  simp only [pathCheck, Bool.and_eq_true] at hp
  exact free (obstruction_gives_cycle c x hx len amb zero p.left p.right
    (chosen _ (of_decide_eq_true hp.1.1)) (chosen _ (of_decide_eq_true hp.1.2)) p.cycle hp.2)

open Finset

def insideCand (g : Graph) : Finset (Fin (2*k) × Fin (2*k)) :=
  univ.filter fun ij => ij.1 < ij.2 ∧ adj g ij.1.val ij.2.val = true ∧
    ∀ q : Fin k, (rootHits g ij.1 q || rootHits g ij.2 q) = true

theorem hits_of_strong_inside {V : Type*} {G H : SimpleGraph V} {g : Graph}
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) {i j : Fin (2*k)} (e : H.Adj (c i) (c j)) (q : Fin k) :
    (rootHits g i q || rootHits g j q) = true := by
  rcases strong e (hpair q) with h | h | h | h | h | h | h | h
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]

theorem interior_le_insideCand {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] {g : Graph} (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) (sub : H ≤ G) :
    (C6ActualIncidence.interiorEdges H c).card ≤ (insideCand (k := k) g).card := by
  classical
  let C := (insideCand (k := k) g).image fun ij => s(c ij.1,c ij.2)
  have add {i j : Fin (2*k)} (lt : i < j) (e : H.Adj (c i) (c j)) :
      s(c i,c j) ∈ C := by
    apply mem_image.mpr
    refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _, lt, (amb _ _).2 (sub e), ?_⟩, rfl⟩
    exact hits_of_strong_inside c amb hpair strong e
  have incl : C6ActualIncidence.interiorEdges H c ⊆ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      have hmem : s(v,w) ∈ H.edgeFinset ∧ (∀ z ∈ s(v,w), z ∈ Set.range c) :=
        mem_filter.mp he
      obtain ⟨i,rfl⟩ := hmem.2 v (Sym2.mem_iff.mpr (Or.inl rfl))
      obtain ⟨j,rfl⟩ := hmem.2 w (Sym2.mem_iff.mpr (Or.inr rfl))
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hmem.1)
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact add lt h
      · exact (h.ne rfl).elim
      · rw [Sym2.eq_swap]
        exact add gt h.symm
  exact (card_le_card incl).trans card_image_le

def rowCount (g : Graph) (i : Fin (2*k)) : Nat :=
  (univ.filter fun j : Fin (2*k) => adj g i.val j.val = true).card

def weightAt (w : Nat) (i : Fin (2*k)) : Nat :=
  if w.testBit i.val then 1 else 0

theorem rowCount_chart {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j)) (i : Fin (2*k)) :
    (univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j)).card = rowCount g i := by
  congr 1
  ext j
  simp [amb]

theorem column_of_allowed_ports {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) (w : Nat) (x : V)
    (sub : H ≤ G) (allowed : ∀ i, H.Adj (c i) x → w.testBit i.val = true) :
    (univ.filter fun i => H.Adj (c i) x).card ≤
      ∑ i, if G.Adj (c i) x then weightAt w i else 0 := by
  calc
    _ ≤ (univ.filter fun i => G.Adj (c i) x ∧ w.testBit i.val = true).card := by
      apply card_le_card
      intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, sub h, allowed i h⟩
    _ = _ := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : G.Adj (c i) x <;> cases hw : w.testBit i.val <;>
        simp [h, hw, weightAt]

end C6Skeleton.Ports

namespace C6Skeleton.ContactMask

open Finset
open C6Skeleton.Ports
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V) :
    Finset (Fin (2*k)) :=
  univ.filter fun i => G.Adj (c i) x

@[simp] theorem mem_contacts [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V)
    (i : Fin (2*k)) : i ∈ contacts G c x ↔ G.Adj (c i) x := by
  simp [contacts]

theorem true_subset [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (sub : H ≤ G) : contacts H c x ⊆ contacts G c x := by
  intro i hi
  apply (mem_contacts c x i).2
  exact sub ((mem_contacts c x i).1 hi)

theorem contact_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) {Δ : ℕ} (cap : G.degree x ≤ Δ) : (contacts G c x).card ≤ Δ := by
  classical
  have incl : (contacts G c x).map c ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi).symm
  have h := card_le_card incl
  rw [card_map] at h
  exact h.trans cap

theorem internal_strict_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (off : ∀ i, x ≠ c i) {i : Fin (2*k)} (hi : i ∈ contacts G c x)
    {Δ : ℕ} (cap : G.degree (c i) ≤ Δ) :
    (univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j)).card < Δ := by
  classical
  let N := ((univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j))).map c
  have fresh : x ∉ N := by
    intro hx
    obtain ⟨j,_,ej⟩ := mem_map.mp hx
    exact off j ej.symm
  have incl : insert x N ⊆ G.neighborFinset (c i) := by
    intro y hy
    rcases mem_insert.mp hy with e | hh
    · rw [e]
      exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi)
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact (G.mem_neighborFinset _ _).2 (mem_filter.mp hj).2
  have h := card_le_card incl
  rw [card_insert_of_notMem fresh] at h
  dsimp [N] at h
  rw [card_map] at h
  have h' := h.trans cap
  omega

theorem missing_requires_contact [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (pairs : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (strong : StrongEdges G H) {i : Fin (2*k)} (hi : i ∈ contacts H c x)
    (j : Fin k) (missing : rootHits g i j = false) :
    pairEnd j false ∈ contacts G c x ∨ pairEnd j true ∈ contacts G c x := by
  have no₁ : i ≠ pairEnd j false := by intro e; simp [rootHits,e] at missing
  have no₂ : i ≠ pairEnd j true := by intro e; simp [rootHits,e] at missing
  have na₁ : ¬ G.Adj (c i) (c (pairEnd j false)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  have na₂ : ¬ G.Adj (c i) (c (pairEnd j true)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  rcases strong ((mem_contacts c x i).1 hi) (pairs j) with e | e | e | e | e | e | e | e
  · exact (no₁ (c.injective e)).elim
  · exact (no₂ (c.injective e)).elim
  · exact (off _ e).elim
  · exact (off _ e).elim
  · exact (na₁ e).elim
  · exact (na₂ e).elim
  · exact Or.inl ((mem_contacts c x _).2 e.symm)
  · exact Or.inr ((mem_contacts c x _).2 e.symm)

theorem no_obstructing_pair [DecidableRel G.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    {a b : Fin (2*k)} (ha : a ∈ contacts G c x) (hb : b ∈ contacts G c x) (w : Nat) :
    cycleWitness (oneOutsideGraph g a b) w = false := by
  cases e : cycleWitness (oneOutsideGraph g a b) w
  · rfl
  · exact (free (obstruction_gives_cycle c x off len amb zero a b
      ((mem_contacts c x a).1 ha).symm ((mem_contacts c x b).1 hb).symm w e)).elim

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def potential (g : Graph) (s : Finset (Fin (2*k))) : Finset (Fin (2*k)) :=
  s.filter fun i => ∀ q : Fin k, rootHits g i q = true ∨
    pairEnd q false ∈ s ∨ pairEnd q true ∈ s

def noSelectedPath (paths : List (ContactPath k)) (s : Finset (Fin (2*k))) : Bool :=
  !paths.any (fun p => decide (p.left ∈ s ∧ p.right ∈ s))

def maskPossible (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Prop :=
  s.card ≤ Δ ∧ (∀ i ∈ s, rowCount g i < Δ) ∧ noSelectedPath paths s = true

instance maskPossibleDecidable (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Decidable (maskPossible g Δ paths s) := by
  unfold maskPossible
  infer_instance

theorem actual_subset_potential [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H) :
    contacts H c x ⊆ potential g (contacts G c x) := by
  intro i hi
  refine mem_filter.mpr ⟨true_subset c x sub hi, ?_⟩
  intro q
  cases h : rootHits g i q
  · exact Or.inr (missing_requires_contact c x off amb hpair strong hi q h)
  · exact Or.inl rfl

theorem actual_mask_possible [Fintype V] [DecidableRel G.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true) :
    maskPossible g Δ paths (contacts G c x) := by
  refine ⟨contact_cap c x (cap x), ?_, ?_⟩
  · intro i hi
    rw [← rowCount_chart c amb]
    exact internal_strict_cap c x off hi (cap (c i))
  · unfold noSelectedPath
    cases h : paths.any (fun p => decide (p.left ∈ contacts G c x ∧ p.right ∈ contacts G c x))
    · rfl
    · obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp h
      obtain ⟨a,b⟩ := of_decide_eq_true yes
      have no := no_obstructing_pair c x off len amb zero free a b p.cycle
      rw [sound p hp] at no
      contradiction

theorem actual_mask_in_bank [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (bank : List (Finset (Fin (2*k))))
    (complete : ∀ s, maskPossible g Δ paths s → (potential g s).Nonempty → s ∈ bank)
    (used : (contacts H c x).Nonempty) :
    contacts G c x ∈ bank := by
  apply complete _ (actual_mask_possible g c x off len amb zero free Δ cap paths sound)
  obtain ⟨i,hi⟩ := used
  exact ⟨i, actual_subset_potential g c x off amb hpair sub strong hi⟩

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem forced_cross {x y : V} (xy : x ≠ y)
    (c : Fin (2*k) ↪ V) (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    {a b : Fin (2*k)} (ab : a ≠ b)
    (ex : H.Adj (c a) x) (ey : H.Adj (c b) y)
    (non : ¬ G.Adj (c a) (c b)) (ncx : ¬ G.Adj x (c b))
    (ncy : ¬ G.Adj (c a) y) (strong : StrongEdges G H) : G.Adj x y := by
  rcases strong ex ey with h | h | h | h | h | h | h | h
  · exact (ab (c.injective h)).elim
  · exact (offy _ h.symm).elim
  · exact (offx _ h).elim
  · exact (xy h).elim
  · exact (non h).elim
  · exact (ncy h).elim
  · exact (ncx h).elim
  · exact h

theorem grow_bits {v : Nat → V} {n : Nat} (g : Graph) (es : List EdgeIndex)
    (base : AmbientBits G v n g) (mapped : ∀ e ∈ es, G.Adj (v e.1) (v e.2)) :
    AmbientBits G v n (es.foldl addEdge g) := by
  induction es generalizing g with
  | nil => exact base
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih (addEdge g e) (base.extend e (mapped e (by simp)))
      (fun f hf => mapped f (by simp [hf]))

def twoOutsideGraph (g : Graph) (s t : List (Fin (2*k))) (bridge : Bool) : Graph :=
  let es := s.map (fun i => (2*k, i.val)) ++ t.map (fun i => (2*k+1, i.val))
  (if bridge then (2*k,2*k+1) :: es else es).foldl addEdge (g ++ [0,0])

theorem two_outside_no_cycle {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) (x y : V) (xy : x ≠ y)
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (s t : List (Fin (2*k))) (hs : ∀ i ∈ s, G.Adj x (c i))
    (ht : ∀ i ∈ t, G.Adj y (c i)) (bridge : Bool)
    (hbridge : bridge = true → G.Adj x y)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6) :
    admissible (twoOutsideGraph g s t bridge) := by
  let lab (i : Nat) : V := if hi : i < 2*k then c ⟨i,hi⟩ else if i = 2*k then x else y
  have atx : lab (2*k) = x := by simp [lab]
  have aty : lab (2*k+1) = y := by simp [lab]
  have core (i : Fin (2*k)) : lab i.val = c i := by simp [lab,i.isLt]
  have out (i : Nat) (hi : ¬ i < 2*k) (hj : i < 2*k+2) :
      (i = 2*k ∧ lab i = x) ∨ (i = 2*k+1 ∧ lab i = y) := by
    by_cases he : i = 2*k
    · exact Or.inl ⟨he, by rw [he]; exact atx⟩
    · have hh : i = 2*k+1 := by omega
      exact Or.inr ⟨hh, by rw [hh]; exact aty⟩
  have inj : InjectiveOnPrefix lab (2*k+2) := by
    intro i j hi hj eq
    by_cases pi : i < 2*k <;> by_cases pj : j < 2*k
    · rw [core ⟨i,pi⟩, core ⟨j,pj⟩] at eq
      exact congrArg Fin.val (c.injective eq)
    · rw [core ⟨i,pi⟩] at eq
      rcases out j pj hj with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
      · exact (offy ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
    · rw [core ⟨j,pj⟩] at eq
      rcases out i pi hi with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨j,pj⟩ (h.symm.trans eq)).elim
      · exact (offy ⟨j,pj⟩ (h.symm.trans eq)).elim
    · rcases out i pi hi with ⟨a,b⟩ | ⟨a,b⟩ <;>
        rcases out j pj hj with ⟨d,e⟩ | ⟨d,e⟩
      · exact a.trans d.symm
      · exact (xy (b.symm.trans (eq.trans e))).elim
      · exact (xy (e.symm.trans (eq.symm.trans b))).elim
      · exact a.trans d.symm
  have base : AmbientBits G lab (2*k+2) (g ++ [0,0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < 2*k
    · have row : (g ++ [0,0])[i]! = g[i]! := row_append_old g i (by omega)
      have old : adj g i j = true := by simpa only [adj,row] using e
      by_cases pj : j < 2*k
      · rw [core ⟨i,pi⟩, core ⟨j,pj⟩]
        exact (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
      · rcases out j pj hj with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · rw [(high ⟨i,pi⟩).1] at old
          contradiction
        · rw [(high ⟨i,pi⟩).2] at old
          contradiction
    · have row : (g ++ [0,0])[i]! = 0 := row_append_zero g i (by omega) (by omega)
      simp [adj,row] at e
  let ls := s.map (fun i => (2*k,i.val)) ++ t.map (fun i => (2*k+1,i.val))
  have mapped : ∀ e ∈ ls, G.Adj (lab e.1) (lab e.2) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [atx,core] using hs i hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [aty,core] using ht i hi
  have all : ∀ e ∈ (if bridge then (2*k,2*k+1) :: ls else ls),
      G.Adj (lab e.1) (lab e.2) := by
    by_cases b : bridge = true
    · intro e he
      simp only [ite_eq_left b, List.mem_cons] at he
      rcases he with rfl | he
      · simp only [atx,aty]
        exact hbridge b
      · exact mapped e he
    · simpa only [ite_eq_right b] using mapped
  exact (grow_bits _ _ base all).cycle_free inj free

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- Computable ordered list with exactly the members of the contact mask. -/
def maskList (s : Finset (Fin (2*k))) : List (Fin (2*k)) :=
  (List.finRange (2*k)).filter (fun i => decide (i ∈ s))

theorem mem_maskList (s : Finset (Fin (2*k))) (i : Fin (2*k)) :
    i ∈ maskList s ↔ i ∈ s := by
  simp [maskList]

/-- A checked cycle on two contact masks rules out those two distinct actual
exterior vertices even when there is no edge between them. -/
theorem pair_contact_cut [DecidableRel G.Adj]
    {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) {x y : V}
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (s t : Finset (Fin (2*k))) (eqx : contacts G c x = s) (eqy : contacts G c y = t)
    (w : Nat)
    (checked : cycleWitness (twoOutsideGraph g (maskList s) (maskList t) false) w = true) :
    x = y := by
  by_contra xy
  have sx : ∀ i ∈ maskList s, G.Adj x (c i) := by
    intro i hi
    have hh := (mem_maskList s i).1 hi
    rw [← eqx] at hh
    exact ((mem_contacts c x i).1 hh).symm
  have sy : ∀ i ∈ maskList t, G.Adj y (c i) := by
    intro i hi
    have hh := (mem_maskList t i).1 hi
    rw [← eqy] at hh
    exact ((mem_contacts c y i).1 hh).symm
  have f := two_outside_no_cycle len high c x y xy offx offy amb
    (maskList s) (maskList t) sx sy false (by intro h; contradiction) free w
  rw [checked] at f
  contradiction

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def spokeCount [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C6ActualIncidence.Exterior c)] (i : Fin (2*k)) : Nat :=
  (univ.filter fun u : C6ActualIncidence.Exterior c => H.Adj (c i) u.val).card

theorem spokeCount_le_budget [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C6ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (i : Fin (2*k)) :
    spokeCount H c i ≤ Δ - rowCount g i := by
  unfold spokeCount
  have le : (univ.filter fun u : C6ActualIncidence.Exterior c => H.Adj (c i) u.val) ⊆
      (univ.filter fun u : C6ActualIncidence.Exterior c => G.Adj (c i) u.val) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hu).2⟩
  apply (card_le_card le).trans
  simpa only [rowCount_chart c amb] using (C6ActualIncidence.row_bound G c i Δ (cap (c i)))

theorem spokeCount_empty [Fintype V] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C6ActualIncidence.Exterior c)] (i : Fin (2*k))
    (none : ∀ x, (∀ j, x ≠ c j) → ¬ H.Adj (c i) x) :
    spokeCount H c i = 0 := by
  unfold spokeCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact none u.val (fun j e => u.property ⟨j,e.symm⟩) (mem_filter.mp hu).2

theorem bound_from_stocks [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C6ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (stock : Fin (2*k) → Nat) (bound : Nat)
    (le : ∀ i, spokeCount H c i ≤ stock i)
    (arith : (insideCand (k := k) g).card + (∑ i, stock i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  have int := interior_le_insideCand c amb hpair strong sub
  have count := C6ActualIncidence.total_le H c cover
  have stocks : (∑ i, spokeCount H c i) ≤ ∑ i, stock i :=
    sum_le_sum fun i _ => le i
  change H.edgeFinset.card ≤ (C6ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at count
  omega

def restrictedStock (g : Graph) (Δ : Nat) (allowed : Finset (Fin (2*k)))
    (i : Fin (2*k)) : Nat := if i ∈ allowed then Δ - rowCount g i else 0

theorem bound_from_allowed_roots [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (allowed : Finset (Fin (2*k)))
    (used : ∀ i x, (∀ j, x ≠ c j) → H.Adj (c i) x → i ∈ allowed)
    (arith : (insideCand (k := k) g).card + (∑ i, restrictedStock g Δ allowed i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  let : Fintype (C6ActualIncidence.Exterior c) := Fintype.ofFinite _
  refine bound_from_stocks g c amb hpair sub strong cover (restrictedStock g Δ allowed) bound ?_ arith
  intro i
  by_cases yes : i ∈ allowed
  · simpa only [restrictedStock, ite_eq_left yes] using spokeCount_le_budget g c amb sub Δ cap i
  · have zero := spokeCount_empty c i (fun x off edge => yes (used i x off edge))
    simp [restrictedStock, yes, zero]

theorem singleton_contact_cut {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (a b : Fin (2*k)) (ab : a ≠ b) (non : adj g a.val b.val = false)
    (nocrossA : ∀ x, (∀ i, x ≠ c i) → H.Adj (c a) x → ¬ G.Adj x (c b))
    (nocrossB : ∀ y, (∀ i, y ≠ c i) → H.Adj (c b) y → ¬ G.Adj (c a) y)
    (w : Nat) (test : cycleWitness (twoOutsideGraph g [a] [b] true) w = true) :
    (∀ x, (∀ i, x ≠ c i) → ¬ H.Adj (c a) x) ∨
    (∀ y, (∀ i, y ≠ c i) → ¬ H.Adj (c b) y) := by
  classical
  by_cases ex : ∃ x, (∀ i, x ≠ c i) ∧ H.Adj (c a) x
  · right
    obtain ⟨x, hx, ha⟩ := ex
    intro y hy hb
    have nx := nocrossA x hx ha
    have ny := nocrossB y hy hb
    have ne : x ≠ y := by intro e; exact nx (e ▸ (sub hb).symm)
    have no : ¬ G.Adj (c a) (c b) := by
      intro h
      have e := (amb a b).2 h
      rw [non] at e
      contradiction
    have cross := forced_cross ne c hx hy ab ha hb no nx ny strong
    have free' := two_outside_no_cycle len high c x y ne hx hy amb [a] [b]
      (by intro i hi; have e : i = a := List.mem_singleton.mp hi; subst i; exact (sub ha).symm)
      (by intro i hi; have e : i = b := List.mem_singleton.mp hi; subst i; exact (sub hb).symm)
      true (fun _ => cross) free w
    rw [test] at free'
    contradiction
  · left
    exact fun x hx ha => ex ⟨x,hx,ha⟩

end C6Skeleton.ContactMask
