import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Checker
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage

/-!
# A common initial state for the two-hub searches

Use labels zero and n − 1 for the hubs. Their neighbourhoods consist of a
possible edge between them, their common neighbours, then the two separate
lists. A four-cycle would be forced by two distinct common neighbours.
After sealing both hubs the degree cap with parameter n − 2 is cubic
on all intermediate labels.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub

open SimpleGraph Completion Orders17 Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n d a c : ℕ}

/-- The flags a and c record adjacency and the number of common neighbours. -/
def firstList (n d a : ℕ) : List ℕ :=
  (if a = 1 then [n-1] else []) ++ List.range' 1 (d-a)

def secondList (d a c : ℕ) : List ℕ :=
  (if a = 1 then [0] else []) ++ List.range' 1 c ++ List.range' (d-a+1) (4-a-c)

def pairEdges (n d a c : ℕ) : List (ℕ × ℕ) :=
  (firstList n d a).map (fun i => (0,i)) ++ (secondList d a c).map (fun i => (n-1,i))

noncomputable def pairStart (n d a c : ℕ) : State :=
  (pairListMask n (pairEdges n d a c), 0, Nat.lor 1 (Nat.shiftLeft 1 (n-1)))

def PairCovered (n d : ℕ) : Prop :=
  ∀ a c, a ≤ 1 → c ≤ 1 → Refuted n (n-2) (pairStart n d a c)

private theorem valid_lists (hd : 4 ≤ d) (ha : a ≤ 1) (hc : c ≤ 1) (hn : d+6 ≤ n) :
    (firstList n d a).Nodup ∧ (firstList n d a).length = d ∧
    (secondList d a c).Nodup ∧ (secondList d a c).length = 4 ∧
    ∀ p ∈ pairEdges n d a c, p.1 < n ∧ p.2 < n := by
  have hf : (firstList n d a).Nodup := by
    unfold firstList
    split <;> simp [List.nodup_range' 1,List.nodup_cons, List.mem_range']
    omega
  have hg : (secondList d a c).Nodup := by
    have ht : (List.range' 1 c ++ List.range' (d-a+1) (4-a-c)).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_range' 1,List.nodup_range' 1,?_⟩
      intro x hx y hy
      rw [List.mem_range'] at hx hy
      omega
    unfold secondList
    rw [List.append_assoc]
    split
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, ht, and_true,
        List.mem_append, List.mem_range']
      omega
    · exact ht
  refine ⟨hf,?_,hg,?_,?_⟩
  · unfold firstList
    split <;> simp <;> omega
  · unfold secondList
    split <;> simp <;> omega
  · intro p hp
    simp only [pairEdges, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · unfold firstList at hi
      split at hi <;> simp [List.mem_range'] at hi <;> dsimp <;> omega
    · unfold secondList at hi
      split at hi <;> simp [List.mem_range'] at hi <;> dsimp <;> omega

private theorem saturated {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {P : ℕ} (hI : Inv H P 0 0) (u : Fin n) (l : List ℕ) (hnd : l.Nodup)
    (hlen : l.length = H.degree u) (hr : ∀ i ∈ l, i < n)
    (hp : ∀ i ∈ l, pb n P u i = true) {b : Fin n} (hab : H.Adj u b) : pb n P u b = true := by
  have hs : finsetOf n l ⊆ H.neighborFinset u := by
    intro i hi
    simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (H.mem_neighborFinset _ _).mpr (hI.pos _ _ (hp i hi))
  have hc : (H.neighborFinset u).card ≤ (finsetOf n l).card := by
    rw [card_neighborFinset_eq_degree, card_finsetOf_eq n hr hnd, hlen]
  have hb : b ∈ finsetOf n l := by
    rw [Finset.eq_of_subset_of_card_le hs hc, mem_neighborFinset]
    exact hab
  simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hp b hb

private theorem pair_inv {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hd : 4 ≤ d) (ha : a ≤ 1) (hc : c ≤ 1) (hn : d+6 ≤ n)
    (h0 : H.degree ⟨0,by omega⟩ = d) (h1 : H.degree ⟨n-1,by omega⟩ = 4)
    (he : ∀ p ∈ pairEdges n d a c, ∀ (i : p.1 < n) (j : p.2 < n),
      H.Adj ⟨p.1,i⟩ ⟨p.2,j⟩) :
    Inv H (pairStart n d a c).1 0 (pairStart n d a c).2.2 := by
  obtain ⟨hf,lf,hg,lg,hr⟩ := valid_lists hd ha hc hn
  have hI : Inv H (pairListMask n (pairEdges n d a c)) 0 0 :=
    ddInit_inv (NonE := []) hr (fun _ h => nomatch h) he (fun _ h => nomatch h)
  refine ⟨hI.pos,hI.neg,hI.symm,?_⟩
  intro x y hx hxy
  change tb (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 (n-1))) x = true at hx
  simp only [tb_lor, tb_one_shiftLeft, Bool.or_eq_true, decide_eq_true_iff] at hx
  rcases hx with h | h
  · have hx0 : x = ⟨0,by omega⟩ := Fin.ext h.symm
    rw [hx0] at hxy ⊢
    have hp (i) (hi : i ∈ firstList n d a) : (0,i) ∈ pairEdges n d a c :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,hi,rfl⟩))
    refine saturated hI _ _ hf (lf.trans h0.symm) (fun i hi => (hr _ (hp i hi)).2) ?_ hxy
    intro i hi
    exact (pb_pairListMask _ hr (by change 0 < n; omega) (hr _ (hp i hi)).2).mpr (Or.inl (hp i hi))
  · have hx1 : x = ⟨n-1,by omega⟩ := Fin.ext h.symm
    rw [hx1] at hxy ⊢
    have hp (i) (hi : i ∈ secondList d a c) : (n-1,i) ∈ pairEdges n d a c :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))
    refine saturated hI _ _ hg (lg.trans h1.symm) (fun i hi => (hr _ (hp i hi)).2) ?_ hxy
    intro i hi
    exact (pb_pairListMask _ hr (by change n-1 < n; omega) (hr _ (hp i hi)).2).mpr (Or.inl (hp i hi))

/-- Reserve the last label for the second hub, leaving an initial interval
for the other nonisolated vertices. -/
private def reindex {m : ℕ} (hm : m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨if i.val = 0 then 0 else if i.val = 1 then n-1 else i.val-1, by
    split_ifs <;> omega⟩
  inj' := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega

private theorem neighbour_lists (h k : V) (hk : h ≠ k) (dh : G.degree h = d)
    (dk : G.degree k = 4) (no4 : ¬HasCycleOfLength G 4) :
    ∃ (a c : ℕ) (L : List V), a ≤ 1 ∧ c ≤ 1 ∧
      (a = 1 → G.Adj h k) ∧ (h :: k :: L).Nodup ∧
      L.length = d-a+(4-a-c) ∧
      (∀ i, i < d-a → ∀ hi : i < L.length, G.Adj h L[i]) ∧
      (∀ i, i < c ∨ d-a ≤ i → ∀ hi : i < L.length, G.Adj k L[i]) := by
  classical
  let a := if G.Adj h k then 1 else 0
  let A := (G.neighborFinset h).erase k
  let B := (G.neighborFinset k).erase h
  let X := A ∩ B
  let Y := A \ B
  let Z := B \ A
  have ha : a ≤ 1 := by unfold a; split <;> omega
  have hA : #A = d-a := by
    by_cases e : G.Adj h k
    · unfold A
      rw [show a = 1 by simp [a,e],
        card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e), card_neighborFinset_eq_degree,dh]
    · simp [A,a,e,dh]
  have hB : #B = 4-a := by
    by_cases e : G.Adj h k
    · have h1 : h ∈ G.neighborFinset k := (G.mem_neighborFinset _ _).mpr e.symm
      unfold B
      rw [card_erase_of_mem h1, card_neighborFinset_eq_degree, dk]
      simp [a,e]
    · have h1 : h ∉ G.neighborFinset k := fun z => e ((G.mem_neighborFinset _ _).mp z).symm
      simp [B,a,e,h1,dk]
  have ah {v} (hv : v ∈ A) : G.Adj h v :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have bk {v} (hv : v ∈ B) : G.Adj k v :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have hc : #X ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
    exact by_contra fun hxy => no4 (hasCycleOfLength_four (ah hx1) (bk hx2).symm
      (bk hy2) (ah hy1).symm hk hxy)
  let L := X.toList ++ Y.toList ++ Z.toList
  have hlen : #X + #Y = d-a := by
    rw [← hA, add_comm]
    exact card_sdiff_add_card_inter A B
  have hlen' : #Z = 4-a-#X := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A, hB] at h
    unfold Z X
    omega
  have hnd : (h :: k :: L).Nodup := by
    have ha1 : h ∉ A := fun e => (ah e).ne rfl
    have ha2 : k ∉ A := by simp [A]
    have hb1 : h ∉ B := by simp [B]
    have hb2 : k ∉ B := fun e => (bk e).ne rfl
    simp only [L,X,Y,Z,List.nodup_cons,List.mem_cons,List.mem_append,List.nodup_append,
      Finset.nodup_toList,mem_toList, mem_inter,mem_sdiff]
    grind
  refine ⟨a,#X,L,ha,hc,?_,hnd,?_,?_,?_⟩
  · unfold a; split <;> simp_all only [zero_ne_one, implies_true]
  · simp only [L,List.length_append,length_toList,hlen,hlen']
  · intro i hi hil
    have hi' : i < (X.toList ++ Y.toList).length := by simpa [hlen] using hi
    unfold L
    rw [List.getElem_append_left hi']
    apply ah
    have hc := List.getElem_mem (l := X.toList ++ Y.toList) hi'
    simp only [List.mem_append,mem_toList,X,Y,mem_inter,mem_sdiff] at hc
    exact hc.elim And.left And.left
  · intro i hi hil
    unfold L
    rcases hi with hi | hi
    · have hi' : i < X.toList.length := by simpa using hi
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi']
      apply bk
      exact (mem_inter.mp (mem_toList.mp (List.getElem_mem hi'))).2
    · have hi' : (X.toList ++ Y.toList).length ≤ i := by simpa [hlen] using hi
      rw [List.getElem_append_right hi']
      apply bk
      exact (mem_sdiff.mp (mem_toList.mp (List.getElem_mem _))).1

/-- At the two exceptional labels we use only the loose upper bound n − 2.
Their true degrees are enforced by the initial neighbourhoods. -/
theorem PairCovered.cycle (covered : PairCovered n d) (hd : 4 ≤ d) (hn : d+6 ≤ n)
    (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k) (dh : G.degree h = d)
    (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (hle : Fintype.card V ≤ n) : HasDyadicCycle G := by
  classical
  by_contra hno
  have no4 : ¬HasCycleOfLength G 4 := fun h => hno h.hasDyadicCycle_of_four
  obtain ⟨a,c,L,ha,hc,hadj,hnd,hlen,hf,hg⟩ := neighbour_lists h k hk dh dk no4
  have hm : (h :: k :: L).length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_univ _
  simp only [List.length_cons] at hm
  let e := m17EquivOfPrefix _ hnd
  let H := G.comap e
  let iso : H ≃g G := comapIso G e
  let f := reindex hle
  let K := H.map f
  let u : Fin (Fintype.card V) := ⟨0,by omega⟩
  let v : Fin (Fintype.card V) := ⟨1,by omega⟩
  have hu : e u = h := m17EquivOfPrefix_lt _ hnd (i := 0) (by simp) u.isLt
  have hv : e v = k := m17EquivOfPrefix_lt _ hnd (i := 1) (by simp) v.isLt
  have h0 : K.degree (f u) = d := by
    unfold K
    rw [degree_map_apply, ← iso.degree_eq]
    change G.degree (e u) = d
    rwa [hu]
  have h1 : K.degree (f v) = 4 := by
    unfold K
    rw [degree_map_apply, ← iso.degree_eq]
    change G.degree (e v) = 4
    rwa [hv]
  have hK : Candidate (n-2) K := by
    have degrees (x : Fin (Fintype.card V)) :
        3 ≤ K.degree (f x) ∧ K.degree (f x) ≤ cap (n-2) (f x) := by
      by_cases hx : x = u
      · subst x
        rw [h0]
        change 3 ≤ d ∧ d ≤ cap (n-2) 0
        simp [cap]; omega
      by_cases hy : x = v
      · subst x
        rw [h1]
        change 3 ≤ 4 ∧ 4 ≤ cap (n-2) (n-1)
        unfold cap
        split <;> omega
      have hx' : e x ≠ h := fun h' => hx (e.injective (h'.trans hu.symm))
      have hy' : e x ≠ k := fun h' => hy (e.injective (h'.trans hv.symm))
      unfold K
      rw [degree_map_apply, ← iso.degree_eq, show G.degree (iso x) = 3 from hcub _ hx' hy']
      unfold cap
      split <;> omega
    refine ⟨?_, ?_, avoids_map f (fun z => hno ((hasDyadicCycle_iff_of_iso iso).mp z))⟩
    · intro x y hxy
      obtain ⟨i,_,_,rfl,_⟩ := (map_adj f H x y).mp hxy
      exact (degrees i).1
    · intro x
      by_cases hx : 0 < K.degree x
      · obtain ⟨y,hxy⟩ := (K.degree_pos_iff_exists_adj x).mp hx
        obtain ⟨i,_,_,rfl,_⟩ := (map_adj f H x y).mp hxy
        exact (degrees i).2
      · omega
  have hL : Local H := local_of_diam ⟨(Iso.comap e G).connected_iff.mpr hdiam.1,
    fun i j => (dist_comap_le e hdiam.1 i j).trans (hdiam.2 _ _)⟩
  have edge (i : ℕ) (hi : i < L.length) :
      e ⟨i+2,by omega⟩ = L[i] := by
    unfold e
    rw [m17EquivOfPrefix_lt _ hnd (by simp; omega)]
    rfl
  have label (i : ℕ) (hi : i < L.length) :
      f ⟨i+2,by omega⟩ = ⟨i+1,by omega⟩ := by
    ext
    change (if i+2 = 0 then 0 else if i+2 = 1 then n-1 else i+2-1) = i+1
    simp
  have adj (ha1 : a = 1) : K.Adj (f u) (f v) := by
    apply (map_adj_apply (f := f)).mpr
    change G.Adj (e u) (e v)
    rw [hu,hv]
    exact hadj ha1
  apply covered a c ha hc K hK (hL.pad f)
  · refine pair_inv hd ha hc hn h0 h1 ?_
    intro p hp _ _
    simp only [pairEdges, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · have hor : (a = 1 ∧ i = n-1) ∨ (1 ≤ i ∧ i < 1+(d-a)) := by
        unfold firstList at hi
        split at hi <;> simp [List.mem_range'_1] at hi <;> omega
      rcases hor with ⟨h1,rfl⟩ | hi'
      · exact adj h1
      have hil : i-1 < L.length := by omega
      have hz : K.Adj (f u) (f ⟨i-1+2,by omega⟩) := by
        apply (map_adj_apply (f := f)).mpr
        change G.Adj (e u) (e _)
        rw [hu,edge _ hil]
        exact hf _ (by omega) hil
      rw [label _ hil] at hz
      convert hz using 1
      · rfl
      exact Fin.ext (by dsimp; omega)
    · have hor : (a = 1 ∧ i = 0) ∨ (1 ≤ i ∧ (i < 1+c ∨ d-a+1 ≤ i) ∧
          i < 1+(d-a)+(4-a-c)) := by
        unfold secondList at hi
        split at hi <;> simp [List.mem_range'_1] at hi <;> omega
      rcases hor with ⟨h1,rfl⟩ | hi'
      · exact (adj h1).symm
      have hil : i-1 < L.length := by omega
      have hz : K.Adj (f v) (f ⟨i-1+2,by omega⟩) := by
        apply (map_adj_apply (f := f)).mpr
        change G.Adj (e v) (e _)
        rw [hv,edge _ hil]
        exact hg _ (by omega) hil
      rw [label _ hil] at hz
      convert hz using 1
      · rfl
      exact Fin.ext (by dsimp; omega)
  · intro i j h
    change pb n 0 i j = true at h
    rw [pb_zero] at h
    contradiction

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub
