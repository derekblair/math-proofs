import C8MatchingBound
import C8ActualWeightedIncidence
import C8MaximumMatchingCount
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace C8Skeleton

def pairEnd (q : Fin 6) (side : Bool) : Fin 12 :=
  ⟨2*q.val+side.toNat, by cases side <;> simp [Bool.toNat] <;> have := q.isLt <;> omega⟩

def rootHits (g : Graph) (a : Fin 12) (q : Fin 6) : Bool :=
  a == pairEnd q false || a == pairEnd q true ||
    adj g a.val (pairEnd q false).val || adj g a.val (pairEnd q true).val

def ChosenContact (g : Graph) (a : Fin 12) (pick : Fin 6 → Bool)
    (u : Fin 12) : Prop :=
  u = a ∨ ∃ q : Fin 6, rootHits g a q = false ∧ u = pairEnd q (pick q)

instance (g : Graph) (a : Fin 12) (pick : Fin 6 → Bool) (u : Fin 12) :
    Decidable (ChosenContact g a pick u) := by unfold ChosenContact; infer_instance

structure ContactPath where
  left : Fin 12
  right : Fin 12
  cycle : Nat

def oneOutsideGraph (g : Graph) (a b : Fin 12) : Graph :=
  addEdge (addEdge (g ++ [0]) (12,a.val)) (12,b.val)

def pathCheck (g : Graph) (a : Fin 12) (pick : Fin 6 → Bool)
    (p : ContactPath) : Bool :=
  decide (ChosenContact g a pick p.left) &&
  decide (ChosenContact g a pick p.right) &&
  cycleWitness (oneOutsideGraph g p.left p.right) p.cycle

def PortHull (g : Graph) (weights : Nat) (paths : List ContactPath) : Prop :=
  ∀ a : Fin 12, weights.testBit a.val = false →
    ∀ pick : Fin 6 → Bool, paths.any (pathCheck g a pick) = true

instance (g : Graph) (weights : Nat) (paths : List ContactPath) :
    Decidable (PortHull g weights paths) := by unfold PortHull; infer_instance

def OutsideZero (g : Graph) : Prop :=
  ∀ i j : Fin 13, i.val = 12 ∨ j.val = 12 → adj (g ++ [0]) i.val j.val = false

instance (g : Graph) : Decidable (OutsideZero g) := by unfold OutsideZero; infer_instance

theorem obstruction_gives_cycle {V : Type*} {G : SimpleGraph V}
    {g : Graph} (c : Fin 12 ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (len : g.length = 12)
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero g) (a b : Fin 12)
    (ha : G.Adj x (c a)) (hb : G.Adj x (c b))
    (w : Nat) (test : cycleWitness (oneOutsideGraph g a b) w = true) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  let lab (i : Nat) : V := if h : i < 12 then c ⟨i,h⟩ else x
  have inj : InjectiveOnPrefix lab 13 := by
    intro i j hi hj e
    by_cases pi : i < 12 <;> by_cases pj : j < 12
    · simp only [lab, dif_pos pi, dif_pos pj] at e
      exact congrArg Fin.val (c.injective e)
    · simp only [lab, dif_pos pi, dif_neg pj] at e
      exact (hx ⟨i,pi⟩ e.symm).elim
    · simp only [lab, dif_neg pi, dif_pos pj] at e
      exact (hx ⟨j,pj⟩ e).elim
    · omega
  have base : AmbientBits G lab 13 (g ++ [0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < 12 <;> by_cases pj : j < 12
    · have hp : i < g.length := by simpa [len] using pi
      have iq : i < (g ++ [0]).length := by simp [len]; omega
      have row : (g ++ [0])[i]! = g[i]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem iq,
          List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_append_left hp]
      have old : adj g i j = true := by simpa only [adj, row] using e
      simpa only [lab, dif_pos pi, dif_pos pj] using (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inr (by change j=12; omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=12; omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=12; omega))
        rw [h] at e
        contradiction)
  have qa : G.Adj (lab 12) (lab a.val) := by simpa [lab, a.isLt] using ha
  have qb : G.Adj (lab 12) (lab b.val) := by simpa [lab, b.isLt] using hb
  have both : AmbientBits G lab 13 (oneOutsideGraph g a b) :=
    (base.extend (12,a.val) qa).extend (12,b.val) qb
  have N := both.1
  let la : Fin (oneOutsideGraph g a b).length ↪ V :=
    ⟨fun i => lab i.val, by
      intro a b he
      exact Fin.ext (inj _ _ (by simpa [N] using a.isLt) (by simpa [N] using b.isLt) he)⟩
  exact witness_ambient G la
    (fun i j e => both.2 _ _ (by simpa [N] using i.isLt) (by simpa [N] using j.isLt) e) test

theorem port_must_be_weighted {V : Type*} {G H : SimpleGraph V}
    {g : Graph} (weights : Nat) (paths : List ContactPath)
    (hull : PortHull g weights paths) (zero : OutsideZero g) (len : g.length = 12)
    (c : Fin 12 ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin 6, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (a : Fin 12) (ha : H.Adj (c a) x) :
    weights.testBit a.val = true := by
  classical
  by_contra hn
  have hbit : weights.testBit a.val = false := by
    cases e : weights.testBit a.val <;> simp_all
  have missing (q : Fin 6) (hm : rootHits g a q = false) :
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
  let pick (q : Fin 6) : Bool := if G.Adj x (c (pairEnd q false)) then false else true
  have chosen (u : Fin 12) (hu : ChosenContact g a pick u) : G.Adj x (c u) := by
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

end C8Skeleton

namespace C8Skeleton

def support6Weights : List Nat := [1365, 1365, 1365, 1365, 1365, 1365, 1373, 1365, 341, 341, 341, 1365, 341, 341]
def support6Paths : List (List ContactPath) := [
  [⟨0, 3, 849896460⟩, ⟨1, 2, 713441308⟩, ⟨1, 3, 847659036⟩, ⟨0, 5, 1420321292⟩, ⟨0, 7, 1990738444⟩, ⟨0, 9, 2561032716⟩, ⟨0, 11, 3129360908⟩],
  [⟨3, 5, 1418076220⟩, ⟨3, 4, 1250304060⟩, ⟨1, 2, 713441308⟩, ⟨0, 5, 1420321292⟩, ⟨0, 4, 1250304780⟩],
  [⟨1, 5, 1418076188⟩, ⟨4, 7, 1988235340⟩, ⟨4, 6, 1786908748⟩, ⟨0, 5, 1418076428⟩, ⟨3, 5, 1415712828⟩],
  [⟨3, 7, 1988370492⟩, ⟨3, 6, 1787043900⟩, ⟨1, 2, 677654556⟩, ⟨0, 2, 713442060⟩],
  [⟨3, 9, 2556698684⟩, ⟨3, 8, 2321817660⟩, ⟨1, 2, 677654556⟩, ⟨0, 2, 713442060⟩],
  [⟨3, 11, 3127124028⟩, ⟨1, 2, 677654556⟩, ⟨3, 10, 2825134140⟩, ⟨0, 2, 713442060⟩],
  [⟨0, 5, 1418080780⟩, ⟨1, 2, 677654556⟩, ⟨1, 3, 946085916⟩, ⟨0, 4, 1250308620⟩],
  [⟨1, 11, 3093569564⟩, ⟨0, 11, 3127394828⟩, ⟨1, 10, 2793676828⟩, ⟨0, 10, 2877702668⟩],
  [⟨3, 11, 3093561916⟩, ⟨2, 11, 3127394348⟩, ⟨9, 10, 2789345436⟩, ⟨8, 10, 2869314188⟩],
  [⟨5, 11, 3093431388⟩, ⟨4, 7, 1988829260⟩, ⟨5, 10, 2793538652⟩, ⟨4, 6, 1790451788⟩, ⟨8, 10, 2871410828⟩, ⟨9, 10, 2789345436⟩],
  [⟨7, 11, 3091334780⟩, ⟨9, 10, 2789345436⟩, ⟨6, 11, 3125289068⟩, ⟨8, 10, 2873499788⟩],
  [⟨0, 3, 849773580⟩, ⟨1, 2, 711475228⟩, ⟨1, 3, 847659036⟩, ⟨0, 2, 714630156⟩],
  [⟨1, 11, 3093569564⟩, ⟨0, 11, 3125305868⟩, ⟨7, 10, 2759984764⟩, ⟨6, 10, 2877562988⟩],
  [⟨3, 11, 3093561916⟩, ⟨7, 10, 2759984764⟩, ⟨2, 11, 3125305388⟩, ⟨6, 10, 2877562988⟩]
]

theorem support6_has_port_hull (j : Fin 14) :
    PortHull supportBank6[j.val]! support6Weights[j.val]! support6Paths[j.val]! := by
  fin_cases j <;> decide +kernel

theorem support6_outside_zero (j : Fin 14) : OutsideZero supportBank6[j.val]! := by
  fin_cases j <;> decide +kernel

#print axioms support6_has_port_hull
#print axioms support6_outside_zero

end C8Skeleton


namespace C8Skeleton
open Finset

def insideCand (g : Graph) : Finset (Fin 12 × Fin 12) :=
  univ.filter fun ij => ij.1 < ij.2 ∧ adj g ij.1.val ij.2.val = true ∧
    ∀ q : Fin 6, (rootHits g ij.1 q || rootHits g ij.2 q) = true

theorem hits_of_strong_inside {V : Type*} {G H : SimpleGraph V} {g : Graph}
    (c : Fin 12 ↪ V)
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin 6, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) {i j : Fin 12} (e : H.Adj (c i) (c j)) (q : Fin 6) :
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
    [DecidableRel H.Adj] {g : Graph} (c : Fin 12 ↪ V)
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin 6, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) (sub : H ≤ G) :
    (C8ActualIncidence.interiorEdges H c).card ≤ (insideCand g).card := by
  classical
  let C := (insideCand g).image fun ij => s(c ij.1,c ij.2)
  have add {i j : Fin 12} (lt : i < j) (e : H.Adj (c i) (c j)) :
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

def rowCount6 (g : Graph) (i : Fin 12) : Nat :=
  (univ.filter fun j : Fin 12 => adj g i.val j.val = true).card

def weightAt6 (w : Nat) (i : Fin 12) : Nat :=
  if w.testBit i.val then 1 else 0

theorem rowCount_chart {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : Graph} (c : Fin 12 ↪ V)
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j)) (i : Fin 12) :
    (univ.filter fun j : Fin 12 => G.Adj (c i) (c j)).card = rowCount6 g i := by
  congr 1
  ext j
  simp [amb]

theorem column_of_allowed_ports {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 12 ↪ V) (w : Nat) (x : V)
    (sub : H ≤ G) (allowed : ∀ i, H.Adj (c i) x → w.testBit i.val = true) :
    (univ.filter fun i => H.Adj (c i) x).card ≤
      ∑ i, if G.Adj (c i) x then weightAt6 w i else 0 := by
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
        simp [h, hw, weightAt6]

theorem support6_num (j : Fin 14) :
    (∀ i : Fin 12, rowCount6 supportBank6[j.val]! i ≤ 7) ∧
    (∑ i, weightAt6 support6Weights[j.val]! i) ≤ 7 ∧
    (insideCand supportBank6[j.val]!).card +
      (∑ i, weightAt6 support6Weights[j.val]! i * (7-rowCount6 supportBank6[j.val]! i)) +
        21 ≤ 7*7 := by
  fin_cases j <;> decide +kernel

theorem support6_num_degree_six (j : Fin 14) :
    (∀ i : Fin 12, rowCount6 supportBank6[j.val]! i ≤ 6) →
    (insideCand supportBank6[j.val]!).card +
      (∑ i, weightAt6 support6Weights[j.val]! i * (6-rowCount6 supportBank6[j.val]! i)) ≤ 23 := by
  fin_cases j <;> decide +kernel

#print axioms interior_le_insideCand
#print axioms support6_num
#print axioms support6_num_degree_six
end C8Skeleton

namespace C8Skeleton

theorem normalized_support6 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 12)
    (spokeH : ∀ j, j < 6 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ j, j < supportBank6.length ∧ ∃ c : Fin 12 ↪ V,
      (∀ a b : Fin 12, adj supportBank6[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 6, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 12 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support6_atlas G H spoke inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 12 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 12) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank6[i.val]!).length = 12 := R.size
  let c : Fin 12 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj supportBank6[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 12 := ⟨2*k.val, by omega⟩
    let b : Fin 12 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 6 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 12) : ∃ j : Fin 12, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

#print axioms normalized_support6
end C8Skeleton

namespace C8Skeleton

open Finset

theorem rowCount_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Fin 12 ↪ V) {g : Graph}
    (amb : ∀ i j : Fin 12, adj g i.val j.val = true ↔ G.Adj (c i) (c j)) (i : Fin 12) :
    rowCount6 g i ≤ G.degree (c i) := by
  classical
  rw [← rowCount_chart c amb i, ← card_map c]
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2

theorem matching_six_supported_bounds {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 12)
    (spokeH : ∀ j, j < 6 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ j, j < 12 ∧ x = spoke j) ∨ (∃ j, j < 12 ∧ y = spoke j))
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7 * Δ - 21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  classical
  obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support6 G H spoke inj spokeH sub strong free
  let J : Fin 14 := ⟨j,hj⟩
  let g := supportBank6[J.val]!
  let w := support6Weights[J.val]!
  have same : ∀ i k : Fin 12, adj g i.val k.val = true ↔ G.Adj (c i) (c k) := amb
  have pairH (q : Fin 6) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
    simpa [pairEnd, Bool.toNat] using pr q
  have cv : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c := by
    intro x y h
    rcases cover h with hx | hy
    · exact Or.inl ((range x).2 hx)
    · exact Or.inr ((range y).2 hy)
  have sizeG : g.length = 12 := by
    have all : ∀ k : Fin 14, supportBank6[k.val]!.length = 12 := by decide +kernel
    exact all J
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have ineq := interior_le_insideCand c same pairH strong sub
  have port (u : C8ActualIncidence.Exterior c) (i : Fin 12) (ha : H.Adj (c i) u.val) :
      w.testBit i.val = true := by
    apply port_must_be_weighted w support6Paths[J.val]! (support6_has_port_hull J)
      (support6_outside_zero J) sizeG c u.val (fun j h => u.property ⟨j,h.symm⟩)
      same pairH sub strong free i ha
  have col (u : C8ActualIncidence.Exterior c) :=
    column_of_allowed_ports c w u.val sub (port u)
  have rc (i : Fin 12) := rowCount_chart c same i
  have caps (i : Fin 12) := cap (c i)
  constructor
  · intro d
    obtain ⟨rows, sumw, start⟩ := support6_num J
    apply C8ActualIncidence.edge_bound_of_base G H c (weightAt6 w)
      (base := 7) (core := (insideCand g).card) caps cv ineq col
      (fun i => by rw [rc]; exact rows i) d sumw
    simpa only [rc] using start
  · intro d
    have dg (i : Fin 12) : rowCount6 g i ≤ 6 := by
      apply (rowCount_le_degree G c same i).trans
      simpa only [d] using caps i
    have rows (i : Fin 12) :
        (univ.filter fun u : C8ActualIncidence.Exterior c => G.Adj (c i) u.val).card
          ≤ 6 - rowCount6 g i := by
      have cap6 : G.degree (c i) ≤ 6 := by simpa only [d] using caps i
      simpa only [rc] using C8ActualIncidence.row_bound G c i 6 cap6
    have out := C8WeightedIncidence.weighted_incidence
      (fun i (u : C8ActualIncidence.Exterior c) => G.Adj (c i) u.val)
      (fun i (u : C8ActualIncidence.Exterior c) => H.Adj (c i) u.val)
      (weightAt6 w) (rowCount6 g) 6 col rows
    have total := C8ActualIncidence.total_le H c cv
    have start := support6_num_degree_six J dg
    change (insideCand g).card + (∑ i, weightAt6 w i * (6-rowCount6 g i)) ≤ 23 at start
    omega

#print axioms matching_six_supported_bounds
end C8Skeleton

namespace C8Skeleton
open C8MaxMatching

/-- Both global upper estimates restricted to a maximum matching of cardinality six. -/
theorem matching_six_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 6 → Bool → V)
    (injective : Function.Injective (fun p : Fin 6 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 6)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7 * Δ - 21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  let pair (i : Nat) : Fin 6 × Bool :=
    (⟨(i/2)%6,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := e (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 12 := by
    intro i j hi hj h
    have he : pair i = pair j := injective h
    have p := congrArg (fun x : Fin 6 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%6 = (j/2)%6 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<6),Nat.mod_eq_of_lt (by omega : j/2<6)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have same (i : Fin 6) : s (2*i.val) = e i false ∧ s (2*i.val+1) = e i true := by
    have a : 2*i.val/2=i.val := by omega
    have b : (2*i.val+1)/2=i.val := by omega
    have c : (2*i.val)%2=0 := by omega
    have d : (2*i.val+1)%2=1 := by omega
    simp [s,pair,a,b,c,d,Nat.mod_eq_of_lt i.isLt]
  have sp (j : Nat) (hj : j < 6) : H.Adj (s (2*j)) (s (2*j+1)) := by
    obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
    rw [h1,h2]
    exact edges ⟨j,hj⟩
  have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 12 ∧ x = s j := by
    obtain ⟨i,b,rfl⟩ := h
    have il := i.isLt
    cases b
    · exact ⟨2*i.val, by omega, (same i).1.symm⟩
    · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
  have hm := reps_matching injective edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card injective]
    exact maximum N h
  apply matching_six_supported_bounds G H s inj sp sub strong free _ Δ cap
  intro x y hxy
  by_contra! no
  have nx := (reps_unmatched_iff e x).2 (fun h => by
    obtain ⟨j,hj,h⟩ := one h
    exact no.1 j hj h)
  have ny := (reps_unmatched_iff e y).2 (fun h => by
    obtain ⟨j,hj,h⟩ := one h
    exact no.2 j hj h)
  exact unmatched_independent hm hmax nx ny hxy.ne hxy

#print axioms matching_six_bounds
end C8Skeleton
