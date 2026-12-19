import HamiltonConnected
import MatchingCycleGlue
import FreshPools

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Restricting the root set preserves the missing-degree cap. -/
theorem missing_degree_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (hSI : S ⊆ I) (D : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D) :
    ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D := by
  intro a ha
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hSI)).trans (hcap a (hSI ha))

/-- Connector requests can be served greedily: each pair forbids at most
2D vertices from a disjoint reservoir. Requests may have repeated endpoints. -/
theorem singleton_reservoir_connectors (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (hSI : S ⊆ I) (D : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (r : List (V × V))
    (hr : ∀ p ∈ r, p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ∉ S ∧ p.2 ∉ S)
    (hsize : 2*D+r.length ≤ S.card) :
    ∃ l : List V, l.Nodup ∧ List.Forall₂
      (fun z p ↦ z ∈ S ∧ G.Adj p.1 z ∧ G.Adj z p.2) l r := by
  classical
  let P := fun p : V × V ↦ S.filter (fun z ↦ G.Adj p.1 z ∧ G.Adj z p.2)
  have hP : ∀ p ∈ r, r.length + (∅ : Finset V).card ≤ (P p).card := by
    intro p hp
    obtain ⟨h1,h2,h1S,h2S⟩ := hr p hp
    let F := I.filter (fun b ↦ b ≠ p.1 ∧ ¬G.Adj p.1 b)
    let B := I.filter (fun b ↦ b ≠ p.2 ∧ ¬G.Adj p.2 b)
    have hF : F.card ≤ D := hcap p.1 h1
    have hB : B.card ≤ D := hcap p.2 h2
    have hCover : S ⊆ (P p ∪ F) ∪ B := by
      intro x hx
      by_cases hf : G.Adj p.1 x
      · by_cases hb : G.Adj x p.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hf,hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSI hx,
            fun he ↦ h2S (he ▸ hx),fun ha ↦ hb ha.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hSI hx,fun he ↦ h1S (he ▸ hx),hf⟩))
    have hC := (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
    have hC' := Finset.card_union_le (P p) F
    simp only [Finset.card_empty,Nat.add_zero]
    omega
  obtain ⟨l,hrel,hn,_⟩ := fresh_pool_word P r ∅ hP
  refine ⟨l,hn,hrel.imp ?_⟩
  intro z p hz
  exact Finset.mem_filter.mp hz

/-- Hamilton-connectivity on the reservoir plus the two ends of the
first path. The first path's internal vertices never enter the return. -/
theorem reservoir_spanning_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (hSI : S ⊆ I) (D : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (x y : V) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y)
    (hxS : x ∉ S) (hyS : y ∉ S) (hSize : 2*D+1 ≤ S.card) :
    ∃ p : List V, PathDensity.InSetPath G.Adj (insert x (insert y S)) p ∧
      p.length = S.card+2 ∧ p.head? = some x ∧ p.getLast? = some y := by
  classical
  let T := insert x (insert y S)
  have hT : T ⊆ I := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      · exact hSI hz
  have hxc : x ∉ insert y S := by simp [hxy,hxS]
  have hTC : T.card = S.card+2 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hxc,Finset.card_insert_of_notMem hyS]
  have hLow (a : V) (ha : a ∈ T) : T.card ≤ (T.filter (G.Adj a)).card+D+1 := by
    let Q := T.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)
    have hQ : Q.card ≤ D := missing_degree_subset G I T hT D hcap a ha
    have hCov : T ⊆ (T.filter (G.Adj a) ∪ Q) ∪ {a} := by
      intro b hb
      by_cases hba : b = a
      · exact Finset.mem_union_right _ (by simp [hba])
      · by_cases he : G.Adj a b
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,he⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hba,he⟩))
    have hC := (Finset.card_le_card hCov).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hC
    have hC' := Finset.card_union_le (T.filter (G.Adj a)) Q
    omega
  obtain ⟨p,hp,hL,hxP,hyP⟩ := PathDensity.spanning_path_prescribed_of_degree G.Adj
    (fun _ _ h ↦ h.symm) (fun _ h ↦ h.ne rfl) T x y (by simp [T]) (by simp [T])
    hxy (by
      intro a ha b hb _ _
      have h1 := hLow a ha
      have h2 := hLow b hb
      omega)
  exact ⟨p,hp,hL.trans hTC,hxP,hyP⟩

theorem exists_append_last_of_getLast {p : List V} {x : V} (h : p.getLast? = some x) :
    ∃ q, p = q++[x] := by
  induction p with
  | nil => simp at h
  | cons a t ih =>
    by_cases ht : t = []
    · subst t
      have he : a = x := by simpa using h
      exact ⟨[],by simp [he]⟩
    · have hl : t.getLast? = some x := by
        rw [←List.getLast?_append_of_ne_nil [a] ht]
        exact h
      obtain ⟨q,hq⟩ := ih hl
      exact ⟨a::q,by simp [hq]⟩

/-- A simple path can be closed through every vertex of a disjoint
reservoir, with no need for a direct edge between its endpoints. -/
theorem cycle_through_singleton_reservoir (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (hSI : S ⊆ I) (D : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hSize : 2*D+1 ≤ S.card)
    (x y : V) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y)
    (p : List V) (hPN : p.Nodup) (hPA : p.IsChain G.Adj)
    (hPX : p.head? = some x) (hPY : p.getLast? = some y)
    (hDis : ∀ a ∈ p, a ∉ S) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = p.length+S.card := by
  have hstart : x::p.tail = p := List.cons_head?_tail (by rw [hPX]; rfl)
  have hxP : x ∈ p := List.mem_of_mem_head? (by rw [hPX]; rfl)
  have hyP : y ∈ p := List.mem_of_mem_getLast? (by rw [hPY]; rfl)
  obtain ⟨r,hr,hrL,hrY,hrX⟩ := reservoir_spanning_path G I S hSI D hcap y x hy hx hxy.symm
    (hDis y hyP) (hDis x hxP) hSize
  have hrstart : y::r.tail = r := List.cons_head?_tail (by rw [hrY]; rfl)
  have htail : r.tail ≠ [] := by
    intro h
    have hl := congrArg List.length hrstart
    simp [h,hrL] at hl
  have hlast : r.tail.getLast? = some x := by
    rw [←List.getLast?_append_of_ne_nil [y] htail]
    exact hrstart.symm ▸ hrX
  obtain ⟨q,hq⟩ := exists_append_last_of_getLast hlast
  have hReturn : y::(q++[x]) = r := by rw [←hq]; exact hrstart
  have hQL : q.length = S.card := by
    have hl := congrArg List.length hReturn
    simp only [List.length_cons,List.length_append,List.length_nil,hrL] at hl
    omega
  have hQN : q.Nodup := by
    have hn : (y::(q++[x])).Nodup := hReturn.symm ▸ hr.1
    exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
  have hIn (a : V) (ha : a ∈ q) : a ∈ S := by
    have hm : a ∈ r := hReturn ▸ List.mem_cons_of_mem _ (List.mem_append_left _ ha)
    have ht := hr.2.2 a hm
    have hn : (y::(q++[x])).Nodup := hReturn.symm ▸ hr.1
    have hAY : a ≠ y := fun he ↦ (List.nodup_cons.mp hn).1
      (he ▸ List.mem_append_left [x] ha)
    have hAX : a ≠ x := by
      intro he
      subst a
      exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2 x ha x (by simp) rfl
    rcases Finset.mem_insert.mp ht with he | ht
    · exact (hAY he).elim
    · rcases Finset.mem_insert.mp ht with he | ht
      · exact (hAX he).elim
      · exact ht
  have hPL : p.tail.length+1 = p.length := by rw [←List.length_cons (a := x),hstart]
  have hp₂ : 2 ≤ p.length := by
    have hh : (p.toFinset).card = p.length := List.toFinset_card_of_nodup hPN
    have hs : ({x,y} : Finset V) ⊆ p.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact List.mem_toFinset.mpr hxP
      · rw [Finset.mem_singleton.mp hz]
        exact List.mem_toFinset.mpr hyP
    have h := Finset.card_le_card hs
    simpa [hxy,hh] using h
  obtain ⟨c,hC,hCL⟩ := PairPaths.cycle_of_return G x y p.tail q (hstart.symm ▸ hPA)
    (hstart.symm ▸ hPN) (hstart.symm ▸ hPY) (hReturn.symm ▸ hr.2.1) hQN
    (fun a ha hp ↦ hDis a (hstart ▸ hp) (hIn a ha)) (by omega)
  exact ⟨c,hC,by omega⟩

#print axioms singleton_reservoir_connectors
#print axioms reservoir_spanning_path
#print axioms cycle_through_singleton_reservoir
end StrongCliqueWeighted
