import MatchingPairRelabel

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

/-- If the start has no contact beyond its own pair, its mate can start
a compatible path, and prefixing the matching edge preserves it. -/
theorem prefix_mate_when_no_cross (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x : V × Bool) (hx : x.1 ∈ S)
    (hno : ¬ HasCross G S x) {l : ℕ} :
    HasLen G S (mate x) l → HasLen G S x (l+1) := by
  intro h
  obtain ⟨t,hp,hL⟩ := h
  have hm : G.Adj x (mate x) := hS.matched x.1 hx x.2
  refine ⟨mate x::t,?_,by simp [hL]⟩
  cases hp with
  | one hya hza hne had => exact .oneMate hx hza (by simpa using hne) hm had
  | oneMate hya hza hne hA hB =>
    exact (hno ⟨_,hza,by simpa using hne,by simpa using hB⟩).elim
  | prepend hya hsep hA hp =>
    exact .prependMate hx (by simpa using hsep) hm hA hp
  | prependMate hya hsep hA hB hp =>
    exact (hno ⟨_,hp.start_mem,by simpa using hsep _ (by simp),by simpa using hB⟩).elim

/-- Above length three there are no path-length exceptions, regardless
of which endpoint has an external contact. -/
theorem long_path_from_any_endpoint (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x : V × Bool) (hx : x.1 ∈ S)
    (l : ℕ) (hl : 4 ≤ l) (hc : l+1 ≤ S.card) :
    HasLen G S x l := by
  classical
  by_cases hC : HasCross G S x
  · by_cases hs : Special G S x
    · exact long_of_special G S hS x hx hs l (by omega) (by omega)
    · exact compatible_path_of_non_special G l S hS x hx hC hs (by omega) hc
  · have hMC := (cross_or_mate_cross G S hS x hx (by omega)).resolve_left hC
    have hx' : (mate x).1 ∈ S := hx
    have hl' : l-1+1 = l := by omega
    rw [← hl']
    apply prefix_mate_when_no_cross G S hS x hx hC
    by_cases hs : Special G S (mate x)
    · exact long_of_special G S hS _ hx' hs _ (by omega) (by omega)
    · exact compatible_path_of_non_special G _ S hS _ hx' hMC hs (by omega) (by omega)

theorem Path.exists_last {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) :
    ∃ r, (x::t).getLast? = some r ∧ r ∈ t ∧ r.1 ∈ S ∧ x.1 ≠ r.1 := by
  let r := t.getLast h.tail_nonempty
  have hLast : (x::t).getLast? = some r := by
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast h.tail_nonempty]
    rfl
  have hr : r ∈ t := List.getLast_mem _
  refine ⟨r,hLast,hr,h.mem_pairs r (List.mem_cons_of_mem _ hr),?_⟩
  intro he
  have hx : x = r := h.last_pair_unique r hLast x (by simp) he
  exact (List.nodup_cons.mp h.nodup).1 (hx.symm ▸ hr)

variable {W : Type*}

/-- Join a simple path to a short return route whose internal vertices
avoid the first path. Returns a Mathlib simple cycle of the exact length. -/
theorem cycle_of_return (G : SimpleGraph W) (x r : W) (t q : List W)
    (hP : (x::t).IsChain G.Adj) (hN : (x::t).Nodup)
    (hLast : (x::t).getLast? = some r) (hQ : (r::(q++[x])).IsChain G.Adj)
    (hQN : q.Nodup) (hDisj : ∀ v ∈ q, v ∉ x::t)
    (hL : 3 ≤ t.length+q.length+1) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length = t.length+q.length+1 := by
  have hn : (x::(t++q)).Nodup := by
    change ((x::t)++q).Nodup
    apply List.nodup_append.mpr
    refine ⟨hN,hQN,?_⟩
    intro a ha b hb h
    exact hDisj b hb (h ▸ ha)
  have hc : (x::((t++q)++[x])).IsChain G.Adj := by
    change ((x::t)++q++[x]).IsChain G.Adj
    rw [List.append_assoc]
    have ht : (q++[x]).IsChain G.Adj := List.IsChain.tail hQ
    apply List.IsChain.append hP ht
    intro a ha b hb
    rw [hLast] at ha
    have har : r = a := by simpa using ha
    subst a
    cases q with
    | nil =>
      have hbx : x = b := by simpa using hb
      subst b
      exact (List.isChain_cons_cons.mp hQ).1
    | cons c q =>
      have hbc : c = b := by simpa using hb
      subst b
      exact (List.isChain_cons_cons.mp hQ).1
  have h := actual_cycle_of_closed_chain G x (t++q) hn hc (by simpa using hL)
  simpa using h

/-- Four short ways to close the path in the three-vertex left-fan case. -/
theorem cycle_of_left_fan_P3 (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y z w : V × Bool)
    (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z) (hXW : G.Adj x w)
    (hYZ : G.Adj y z) (hZW : G.Adj z w)
    (l : ℕ) (hp : HasLen G (((S.erase x.1).erase y.1).erase z.1) w l) :
    ∃ p : G.Walk w w, p.IsCycle ∧ p.length = l+4 := by
  obtain ⟨t,ht,hL⟩ := hp
  obtain ⟨r,hr,_,hrS,hrw⟩ := ht.exists_last
  have hS' (v : V × Bool) (hv : v ∈ w::t) :
      (v.1 ≠ x.1 ∧ v.1 ≠ y.1 ∧ v.1 ≠ z.1) ∧ v.1 ∈ S := by
    obtain ⟨hz,hh⟩ := Finset.mem_erase.mp (ht.mem_pairs v hv)
    obtain ⟨hy,hh⟩ := Finset.mem_erase.mp hh
    obtain ⟨hx,hs⟩ := Finset.mem_erase.mp hh
    exact ⟨⟨hx,hy,hz⟩,hs⟩
  have hrIn : r ∈ w::t := getLast?_mem_word hr
  obtain ⟨⟨hrx,hry,hrz⟩,hrS⟩ := hS' r hrIn
  have noX : x ∉ w::t := fun h ↦ (hS' x h).1.1 rfl
  have noXm : mate x ∉ w::t := fun h ↦ (hS' (mate x) h).1.1 rfl
  have noY : y ∉ w::t := fun h ↦ (hS' y h).1.2.1 rfl
  have noZ : z ∉ w::t := fun h ↦ (hS' z h).1.2.2 rfl
  have noRm : mate r ∉ w::t := ht.last_mate_not_mem hr
  have hxM : G.Adj x (mate x) := hS.matched x.1 hx x.2
  have hrM : G.Adj r (mate r) := hS.matched r.1 hrS r.2
  have close (q : List (V × Bool)) (hs : q.length = 3)
      (hn : q.Nodup) (hd : ∀ v ∈ q, v ∉ w::t)
      (hchain : (r::(q++[w])).IsChain G.Adj) :
      ∃ p : G.Walk w w, p.IsCycle ∧ p.length = l+4 := by
    obtain ⟨p,hp,hq⟩ := cycle_of_return G w r t q ht.adj_chain ht.nodup hr
      hchain hn hd (by omega)
    exact ⟨p,hp,by omega⟩
  have pair_ne (a b : V × Bool) (h : a.1 ≠ b.1) : a ≠ b :=
    fun he ↦ h (congrArg Prod.fst he)
  rcases cross_contact_of_pair G S hS r x hrS hx hrx with h | h | h | h
  · apply close [x,y,z] rfl
    · simp [pair_ne _ _ hxy,pair_ne _ _ hxz,pair_ne _ _ hyz]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,h,hXY,hYZ,hZW]
  · apply close [mate x,x,z] rfl
    · simp [mate_ne x,pair_ne (mate x) _ hxz,pair_ne _ _ hxz]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,h,hxM.symm,hXZ,hZW]
  · apply close [mate r,x,z] rfl
    · simp [pair_ne (mate r) _ hrx,pair_ne (mate r) _ hrz,pair_ne _ _ hxz]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,hrM,h,hXZ,hZW]
  · apply close [mate r,mate x,x] rfl
    · simp [pair_ne (mate r) (mate x) hrx,pair_ne (mate r) x hrx,mate_ne x]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,hrM,h,hxM.symm,hXW]

#print axioms long_path_from_any_endpoint
#print axioms cycle_of_left_fan_P3
end StrongCliqueWeighted.PairPaths
