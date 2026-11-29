import C8MatchingBound
import C8ActualWeightedIncidence
open scoped BigOperators
namespace C8Skeleton.Ports

variable {k : ℕ}

def pairEnd (q : Fin k) (side : Bool) : Fin (2*k) :=
  ⟨2*q.val+side.toNat, by cases side <;> simp [Bool.toNat] <;> have := q.isLt <;> omega⟩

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
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  let lab (i : Nat) : V := if h : i < (2*k) then c ⟨i,h⟩ else x
  have inj : InjectiveOnPrefix lab (2*k+1) := by
    intro i j hi hj e
    by_cases pi : i < (2*k) <;> by_cases pj : j < (2*k)
    · simp only [lab, dif_pos pi, dif_pos pj] at e
      exact congrArg Fin.val (c.injective e)
    · simp only [lab, dif_pos pi, dif_neg pj] at e
      exact (hx ⟨i,pi⟩ e.symm).elim
    · simp only [lab, dif_neg pi, dif_pos pj] at e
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
      simpa only [lab, dif_pos pi, dif_pos pj] using (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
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
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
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
      · simpa [pick,p] using p
      · have qq := (missing q hm).resolve_left p
        simpa [pick,p] using qq
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (hull a hbit pick)
  simp only [pathCheck, Bool.and_eq_true] at hp
  exact free (obstruction_gives_cycle c x hx len amb zero p.left p.right
    (chosen _ (of_decide_eq_true hp.1.1)) (chosen _ (of_decide_eq_true hp.1.2)) p.cycle hp.2)

#print axioms obstruction_gives_cycle
#print axioms port_must_be_weighted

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
    (C8ActualIncidence.interiorEdges H c).card ≤ (insideCand (k := k) g).card := by
  classical
  let C := (insideCand (k := k) g).image fun ij => s(c ij.1,c ij.2)
  have add {i j : Fin (2*k)} (lt : i < j) (e : H.Adj (c i) (c j)) :
      s(c i,c j) ∈ C := by
    apply mem_image.mpr
    refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _, lt, (amb _ _).2 (sub e), ?_⟩, rfl⟩
    exact hits_of_strong_inside c amb hpair strong e
  have incl : C8ActualIncidence.interiorEdges H c ⊆ C := by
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


#print axioms interior_le_insideCand
#print axioms rowCount_chart
#print axioms column_of_allowed_ports
end C8Skeleton.Ports
