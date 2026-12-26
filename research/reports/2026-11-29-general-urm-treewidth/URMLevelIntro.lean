import URMLevelFrame

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

theorem build_intro (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f)
    (a : Ready M td f x.1.state.2.2) (fr : Frame M td f x p) (hit : u ∈ satVerts M)
    (c : ↥(Introduce.cells x.1.state.2.2))
    (w : Weft) (hw : w ∈ weave x.2 [true]) (test : seen w = addMoves _ c) :
    ∃ s, (Frame M (.introV u td) f (Bundle.activate (f u) x.1 c,bits w) s ∧
      Same (Graph.ground M td) p s) ∧ splitAt (Graph.ground M td) {u} s = w.map direction := by
  obtain ⟨φ,rep,m⟩ := fr
  let z := x.1.state.2.2
  obtain ⟨α,β,θ,old,new,shape,marks⟩ := place rep.origin (Finset.Subset.refl _) m
    (single_mask (p u)) hw (L := Introduce.oldValues z c) (R := {Introduce.newValue z c}) test
  have child : InjectiveOnBag td.bag f := fun i hi j hj =>
    fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  let s := fun i => if i = u then β (p u) else α (p i)
  have left (i) (hi : i ∈ Graph.ground M td) : α (p i) = s i :=
    (if_neg (fun e => h.1 (e ▸ (mem_inter.mp hi).1))).symm
  have atU : s u = β (p u) := if_pos rfl
  have moved := (rep.shift child α).replace (σ := s) h.2.2 (fun i hi => (left i hi).symm)
  rw [shift_reads] at old
  have pin := match_pins z z.1 rfl some c.val (mem_filter.mp c.property).2.2 (φ.trans α) θ old
  have fresh : scale θ (Introduce.value z (f u) c (.inl (f u))) = s u := by
    rw [Introduce.value,if_pos rfl,atU]
    rw [image_singleton,image_singleton,singleton_inj] at new
    exact new
  obtain ⟨ψ,parent,vals⟩ := moved.activate h fit a (a.vacant h fit) hit c θ pin fresh
  rw [moved_image α left,image_singleton,← atU] at shape marks
  refine ⟨s,⟨⟨ψ,parent,?_⟩,same_move α left⟩,?_⟩
  · change mask ((Graph.ground M (.introV u td)).image s)
      (readRanks (canonical (Introduce.activate z (f u) c)) ψ) = bits w
    rw [vals,ground_add M td hit,image_union,image_singleton]
    exact marks
  · rw [splitAt,image_singleton]
    exact shape

theorem intro_book (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) (a : Ready M td f x.1.state.2.2)
    (fr : Frame M td f x p) (hit : u ∈ satVerts M) :
    Book (Graph.ground M (.introV u td))
      (fun s => IsRankCert G M s ∧ Same (Graph.ground M td) p s)
      (fun y s => Frame M (.introV u td) f y s ∧ Same (Graph.ground M td) p s)
      (rise (f u) x) := by
  let z := x.1.state.2.2
  have nd : (insertCodes z).Nodup := by
    unfold insertCodes enumerate
    apply Finset.sort_nodup
  rw [ground_add M td hit]
  refine Book.choices (A := Graph.ground M td) (B := {u}) subset_union_left subset_union_right
    x.2 [true] (insertCodes z) nd (addMoves z) (add_inj z)
    (fun c => some (Prod.mk (Bundle.activate (f u) x.1 c))) ?_ ?_ ?_
  · exact fun _ s t hs ht => same_union (hs.2.symm.trans ht.2) (same_single u s t)
  · intro s hs
    have child : InjectiveOnBag td.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    obtain ⟨φ,rep,m⟩ := fr.relabel h.2.2 child hs.2
    obtain ⟨c,θ,pin,new⟩ := intro_code z φ (f u) (s u)
    have l := code_values z _ rfl some c.val φ θ pin
    have r : ({Introduce.newValue z c} : Finset ℕ).image (scale θ) = {s u} := by
      rw [Introduce.value,if_pos rfl] at new
      rw [image_singleton]
      exact congrArg (fun i : ℚ => ({i} : Finset ℚ)) new
    refine ⟨c,by simp only [insertCodes,enumerate,mem_sort,mem_attach],rfl,?_⟩
    simp only [splitAt,image_singleton]
    exact read_route rep.origin (Finset.Subset.refl _) m (single_mask (s u)) θ l r
  · intro c g e w hw test
    cases Option.some.inj e
    exact build_intro h fit a fr hit c w hw test

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.build_intro
#print axioms URMForestLift.Reduction.Cut.Census.intro_book
