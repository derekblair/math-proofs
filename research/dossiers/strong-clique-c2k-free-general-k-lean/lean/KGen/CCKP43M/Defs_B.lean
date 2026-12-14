module

public import KGen.CCKP43M.Defs_A

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 4. List-Based Simple Paths, Cycle Gluing, and Cycle Degree ≥ 2 -/

/-- The list of consecutive edges along a vertex list. -/
def pathEdges {V : Type*} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: t => s(u, v) :: pathEdges (v :: t)

lemma pathEdges_append_cons {V : Type*} :
    ∀ (P : List V) (hP : P ≠ []) (y : V) (Q : List V),
      pathEdges (P ++ y :: Q) = pathEdges P ++ s(P.getLast hP, y) :: pathEdges (y :: Q)
  | [], hP, _, _ => absurd rfl hP
  | [a], _, y, Q => by simp [pathEdges]
  | a :: b :: t, _, y, Q => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := pathEdges_append_cons (b :: t) hbt y Q
    change s(a, b) :: pathEdges (b :: t ++ y :: Q) =
      s(a, b) :: pathEdges (b :: t) ++ s((b :: t).getLast hbt, y) :: pathEdges (y :: Q)
    rw [ih]
    rfl

lemma mem_of_mem_pathEdges {V : Type*} {P : List V} {e : Sym2 V} {w : V}
    (he : e ∈ pathEdges P) (hw : w ∈ e) : w ∈ P := by
  match P with
  | [] => simp [pathEdges] at he
  | [_] => simp [pathEdges] at he
  | u :: v :: t =>
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem u (mem_of_mem_pathEdges he' hw)

lemma mem_pathEdges_endpoints {V : Type*} :
    ∀ {P : List V} {a b : V}, P.Nodup → P.head? = some a → s(a, b) ∈ pathEdges P →
      ∃ t, P = a :: b :: t
  | [], _, _, _, hhead, _ => by simp at hhead
  | [_], _, _, _, _, he => by simp [pathEdges] at he
  | x :: y :: t, a, b, hnd, hhead, he => by
    simp only [List.head?, Option.some.injEq] at hhead
    obtain rfl : x = a := hhead
    change s(x, b) ∈ s(x, y) :: pathEdges (y :: t) at he
    rw [List.mem_cons] at he
    rcases he with heq | he'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hxy, _⟩
      · exact ⟨t, rfl⟩
      · exfalso
        rw [List.nodup_cons] at hnd
        exact hnd.1 (hxy ▸ List.mem_cons_self)
    · exfalso
      rw [List.nodup_cons] at hnd
      exact hnd.1 (mem_of_mem_pathEdges he' (Sym2.mem_mk_left x b))

lemma mem_pathEdges_of_last {V : Type*} :
    ∀ {P : List V} {r : V} {e : Sym2 V},
      P.Nodup → P.getLast? = some r → e ∈ pathEdges P → r ∈ e →
      ∃ h : pathEdges P ≠ [], e = (pathEdges P).getLast h
  | [], _, _, _, hlast, _, _ => by simp at hlast
  | [_], _, _, _, _, he, _ => by simp [pathEdges] at he
  | [x, y], r, e, _, _, he, _ => by
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    exact ⟨List.cons_ne_nil _ _, he⟩
  | x :: y :: z :: t, r, e, hnd, hlast, he, hr => by
    have hlast_yz : (y :: z :: t).getLast? = some r := by
      simpa [List.getLast?] using hlast
    have hr_mem_zt : r ∈ z :: t := by
      have hzt : z :: t ≠ [] := List.cons_ne_nil z t
      have hlast_zt : (z :: t).getLast? = some r := by
        simpa [List.getLast?] using hlast_yz
      rw [List.getLast?_eq_some_getLast hzt, Option.some.injEq] at hlast_zt
      rw [← hlast_zt]
      exact List.getLast_mem hzt
    change e ∈ s(x, y) :: pathEdges (y :: z :: t) at he
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exfalso
      rw [Sym2.mem_iff] at hr
      rw [List.nodup_cons] at hnd
      have hnd2 := List.nodup_cons.mp hnd.2
      rcases hr with rfl | rfl
      · exact hnd.1 (List.mem_cons_of_mem y hr_mem_zt)
      · exact hnd2.1 hr_mem_zt
    · obtain ⟨hne, heq⟩ := mem_pathEdges_of_last hnd.of_cons hlast_yz he' hr
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simpa [pathEdges, List.getLast_cons hne] using heq

/-- Definitional last element of a non-empty list `a :: t`. -/
def listEnd {V : Type*} : V → List V → V
  | a, [] => a
  | _, b :: rest => listEnd b rest

lemma listEnd_eq_getLast {V : Type*} :
    ∀ (a : V) (t : List V), listEnd a t = (a :: t).getLast (List.cons_ne_nil a t)
  | _, [] => rfl
  | _, b :: rest => listEnd_eq_getLast b rest

/-- Convert a vertex list forming an `Adj`-chain into a `SimpleGraph.Walk`. -/
def listToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), (a :: t).IsChain G.Adj → G.Walk a (listEnd a t)
  | _, [], _ => Walk.nil
  | a, b :: rest, h =>
    have hab : G.Adj a b := (List.isChain_cons_cons.mp h).1
    have ht : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
    Walk.cons hab (listToWalk b rest ht)

@[simp]
lemma listToWalk_support {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : (a :: t).IsChain G.Adj),
      (listToWalk a t h).support = a :: t
  | a, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_support b rest (List.isChain_cons_cons.mp h).2]

@[simp]
lemma listToWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : (a :: t).IsChain G.Adj),
      (listToWalk a t h).length = t.length
  | a, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_length b rest (List.isChain_cons_cons.mp h).2]

lemma listToWalk_isPath {V : Type*} {G : SimpleGraph V} (a : V) (t : List V)
    (h : (a :: t).IsChain G.Adj) (hnd : (a :: t).Nodup) :
    (listToWalk a t h).IsPath := by
  rw [Walk.isPath_def, listToWalk_support]
  exact hnd

/-- Bridge from a cyclic `List V` to Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem list_to_isCycle {V : Type*} {G : SimpleGraph V} (L : List V)
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hchain : L.IsChain G.Adj)
    (hclose : G.Adj (L.getLast (by intro h; simp [h] at h3))
                    (L.head (by intro h; simp [h] at h3))) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L.length := by
  match L with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | u :: v :: w :: rest =>
    have huv : G.Adj u v := (List.isChain_cons_cons.mp hchain).1
    have hvt : (v :: w :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
    have hnd_u : u ∉ v :: w :: rest := (List.nodup_cons.mp hnd).1
    have hnd_vt : (v :: w :: rest).Nodup := (List.nodup_cons.mp hnd).2
    let q := listToWalk v (w :: rest) hvt
    have hq_path : q.IsPath := listToWalk_isPath v (w :: rest) hvt hnd_vt
    have hclose' : G.Adj (listEnd v (w :: rest)) u := by
      rw [listEnd_eq_getLast]
      exact hclose
    let q' := q.concat hclose'
    have hq'_path : q'.IsPath := (Walk.concat_isPath_iff hclose').mpr ⟨hq_path, by
      dsimp [q]
      rw [listToWalk_support]
      exact hnd_u⟩
    have hnot_edge : s(u, v) ∉ q'.edges := by
      simp only [q', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hmem | heq)
      · exact hnd_u (by
          have hs := q.fst_mem_support_of_mem_edges hmem
          dsimp [q] at hs
          rwa [listToWalk_support] at hs)
      · have hvr : v = listEnd v (w :: rest) ∨ v = u := by
          have hmem_uv : v ∈ s(u, v) := Sym2.mem_mk_right u v
          rw [heq, Sym2.mem_iff] at hmem_uv
          exact hmem_uv
        rcases hvr with hvr | hvu
        · rw [listEnd_eq_getLast] at hvr
          have hmem_wt : (w :: rest).getLast (List.cons_ne_nil w rest) ∈ w :: rest :=
            List.getLast_mem (List.cons_ne_nil w rest)
          have hlast_eq : (v :: w :: rest).getLast (List.cons_ne_nil v (w :: rest)) =
              (w :: rest).getLast (List.cons_ne_nil w rest) := rfl
          rw [hlast_eq] at hvr
          exact (List.nodup_cons.mp hnd_vt).1 (hvr ▸ hmem_wt)
        · exact hnd_u (hvu ▸ List.mem_cons_self)
    refine ⟨u, Walk.cons huv q', (Walk.cons_isCycle_iff q' huv).mpr ⟨hq'_path, hnot_edge⟩, ?_⟩
    simp [q', q, Walk.length_concat]

/-- Glue a simple path `P` (head `x`, last `r`) and a vertex-disjoint simple path `Q`
    (with closing edges `r ~ Q.head` and `Q.getLast ~ x`) into a `Walk.IsCycle`. -/
theorem glue_path_cycle {V : Type*} {G : SimpleGraph V} {x r : V} (P Q : List V)
    (h3 : 3 ≤ P.length + Q.length)
    (hP_head : P.head? = some x) (hP_last : P.getLast? = some r)
    (hP_nd : P.Nodup) (hP_chain : P.IsChain G.Adj)
    (hQ_ne : Q ≠ []) (hQ_nd : Q.Nodup) (hQ_chain : Q.IsChain G.Adj)
    (hdisj : ∀ q ∈ Q, q ∉ P)
    (hrq : G.Adj r (Q.head hQ_ne)) (hqx : G.Adj (Q.getLast hQ_ne) x) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = P.length + Q.length := by
  have hP_ne : P ≠ [] := by
    intro h
    simp [h] at hP_head
  have hlen : 3 ≤ (P ++ Q).length := by simpa [List.length_append] using h3
  have hnd : (P ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hP_nd, hQ_nd, fun a ha b hb => by
      rintro rfl
      exact hdisj a hb ha⟩
  have hchain : (P ++ Q).IsChain G.Adj := by
    refine hP_chain.append hQ_chain ?_
    intro a ha b hb
    rw [hP_last, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head hQ_ne, Option.mem_some_iff] at hb
    subst ha hb
    exact hrq
  have hlast_eq : (P ++ Q).getLast (by intro h; simp [h] at hlen) = Q.getLast hQ_ne :=
    List.getLast_append_of_right_ne_nil P Q hQ_ne
  have hhead_eq : (P ++ Q).head (by intro h; simp [h] at hlen) = x := by
    rw [List.head_append_of_ne_nil hP_ne]
    have h1 := List.head?_eq_some_head hP_ne
    rw [hP_head, Option.some.injEq] at h1
    exact h1.symm
  have hclose : G.Adj ((P ++ Q).getLast (by intro h; simp [h] at hlen))
      ((P ++ Q).head (by intro h; simp [h] at hlen)) := by
    rw [hlast_eq, hhead_eq]
    exact hqx
  obtain ⟨u, p, hp, hplen⟩ := list_to_isCycle (P ++ Q) hlen hnd hchain hclose
  exact ⟨u, p, hp, by simpa [List.length_append] using hplen⟩

/-- Every vertex on a `Walk.IsCycle` has at least two distinct neighbors in `G`. -/
theorem isCycle_exists_two_adj {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) {w : V} (hw : w ∈ p.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj w a ∧ G.Adj w b := by
  have h3 := hp.three_le_length
  obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi_lt : ∃ j < p.length, p.getVert j = p.getVert i := by
    rcases lt_or_eq_of_le hi_le with hlt | rfl
    · exact ⟨i, hlt, rfl⟩
    · exact ⟨0, by omega, by simp⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := hi_lt
  rw [← hj_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine ⟨p.getVert 1, p.getVert (p.length - 1), ?_, ?_, ?_⟩
    · intro heq
      have hinj := hp.getVert_injOn' (by simp; omega) (by simp) heq
      omega
    · exact p.adj_getVert_succ (by omega)
    · have h_end := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h_end
      rw [p.getVert_zero]
      exact h_end.symm
  · refine ⟨p.getVert (j - 1), p.getVert (j + 1),
      hp.getVert_sub_one_ne_getVert_add_one (by omega), ?_, ?_⟩
    · have h1 := p.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h1.symm
    · exact p.adj_getVert_succ hj_lt

#print axioms StrongAdj
#print axioms IsStrongCliqueSet
#print axioms IsMatchingSet
#print axioms strongAdj_iff_lineGraph_edist_le_two
#print axioms isMatchingSet_of_subgraph_isMatching
#print axioms exists_subgraph_isMatching_of_isMatchingSet
#print axioms list_to_isCycle
#print axioms glue_path_cycle
#print axioms isCycle_exists_two_adj


end

end KGen.CCKP43M
