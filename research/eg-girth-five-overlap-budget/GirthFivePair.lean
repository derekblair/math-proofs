namespace OppositeHexAtlas.Overlap
def cutoffs348 := [3,4,8]
def search348 (F : Chart) : Option Face :=
  cutoffs348.findSome? fun n =>
    (vs F).findSome? fun root => searchAux (es F) root (n-1) root [root]
def witness348 (F : Chart) (p : Face) : Bool :=
  cutoffs348.contains p.length && distinct p && (fed p).all (fun e => (es F).contains e)
def closes348 (F : Chart) : Bool :=
  match search348 F with
  | none => false
  | some p => witness348 F p

set_option maxRecDepth 100000 in
theorem checked348 : badRows.all (fun q => closes348 [firstRing,q]) = true := by native_decide

theorem numeric348 (q : Face) (hq : q∈faces) (hg : gate q = true) :
    properPair firstRing q = true ∨
    ∃ p, p.length∈cutoffs348 ∧ p.Nodup ∧ (∀ e∈fed p, e∈es [firstRing,q]) := by
  cases hp : properPair firstRing q
  · right
    have hm : q∈badRows := List.mem_filter.mpr ⟨hq, by simp [hp,hg]⟩
    have hc := List.all_eq_true.mp checked348 q hm
    unfold closes348 at hc
    cases hs : search348 [firstRing,q] with
    | none => simp [hs] at hc
    | some p =>
      simp only [hs,witness348,Bool.and_eq_true,List.contains_iff_mem] at hc
      exact ⟨p,hc.1.1,distinct_reflect _ hc.1.2,fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 e he)⟩
  · exact .inl rfl
#print axioms numeric348
end OppositeHexAtlas.Overlap

namespace ChartGates
open OppositeHexAtlas ChartRename
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem hex_pair_proper_or_348 (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r s : List V) (hr : r.length=6) (hs : s.length=6) (hrn : r.Nodup) (hsn : s.Nodup)
    (wedges : ([r,s].flatMap rawWedges).Pairwise (fun a b => ¬WedgeConflict a b))
    (edges : ∀ p∈[r,s], ∀ a b, (a,b)∈rawPairs p → G.Adj a b) :
    ProperFaces r s ∨ ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ (w.length=3 ∨ w.length=4 ∨ w.length=8) := by
  classical
  obtain ⟨a,b,c,d,e,f,heq⟩ := length_six_form r hr
  obtain ⟨a',b',c',d',e',f',heq'⟩ := length_six_form s hs
  let old := Overlap.firstRing
  let u : Nat→V := fun i => r.getD i a
  let v : Fin 6→V := fun i => s.getD i.val a'
  let codes : Fin 6→Nat := code old u v 6
  let q : Face := [codes 0,codes 1,codes 2,codes 3,codes 4,codes 5]
  let g := extend u v 6
  let F : Chart := [old,q]
  have hOld : ∀ x∈old, x<6 := by
    intro x hx
    simp only [old,Overlap.firstRing,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  have hU : ∀ x∈old, ∀ y∈old, u x = u y → x=y := by
    intro x hx y hy h
    apply getD_inj_bounded r a hrn x y
    · simpa [hr] using hOld x hx
    · simpa [hr] using hOld y hy
    · exact h
  have hV : ∀ i j, v i=v j → i=j := by
    intro i j h
    exact Fin.ext (getD_inj_bounded s a' hsn i.val j.val
      (by simpa [hs] using i.isLt) (by simpa [hs] using j.isLt) h)
  have hq : q∈Overlap.faces := by
    apply Overlap.mem_faces
    intro i
    rcases code_admits old u v 6 i with ⟨ho,_⟩ | ⟨he,_⟩
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right old (List.mem_singleton.mpr he)
  have hri : old.map g = r := by
    calc
      _ = old.map u := List.map_congr_left (fun x hx => extend_old old u v 6 hOld x hx)
      _ = _ := by simp [old,Overlap.firstRing,u,heq]
  have ec (i : Fin 6) : g (codes i) = v i := extend_code old u v 6 hOld i
  have hqi : q.map g = s := by
    simp [q,ec,v,heq']
  have hFi : F.map (·.map g) = [r,s] := by simp [F,hri,hqi]
  have used : ∀ x∈F.flatten, Used old u v 6 x := by
    intro x hx
    change x∈old ++ (q ++ []) at hx
    rcases List.mem_append.mp hx with ho|hn
    · exact .inl ho
    simp only [List.append_nil,q,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with h|h|h|h|h|h
    · exact .inr ⟨0,h.symm⟩
    · exact .inr ⟨1,h.symm⟩
    · exact .inr ⟨2,h.symm⟩
    · exact .inr ⟨3,h.symm⟩
    · exact .inr ⟨4,h.symm⟩
    · exact .inr ⟨5,h.symm⟩
  have hi : ∀ x∈F.flatten, ∀ y∈F.flatten, g x=g y → x=y := by
    intro x hx y hy
    exact extend_inj old u v 6 hOld hU hV x y (used x hx) (used y hy)
  have hge := loose_edges_preserved F g G.Adj (fun _ _ h => G.symm h) (hFi.symm ▸ edges)
  have hgate : Overlap.gate q = true := by
    have hqn : q.Nodup := nodup_of_map_init g q (hqi.symm ▸ hsn)
    change (distinct q && distinct (F.flatMap fwed) &&
      (vs F).all (fun a => (neighbors (es F) a).length ≤ 3)) = true
    rw [nodup_distinct _ hqn,wedges_reflect F g (hFi.symm ▸ wedges),
      degree_reflect F g G.Adj hd hi hge]
    rfl
  rcases Overlap.numeric348 q hq hgate with hp | ⟨p,hp,pn,pe⟩
  · left
    have hh := numeric_proper_transfers g old q
      (fun x hx y hy => hi x (by simp [F,hx]) y (by simp [F,hy])) hp
    rwa [hri,hqi] at hh
  · right
    have pl : 3≤p.length := by
      simp [Overlap.cutoffs348] at hp
      omega
    obtain ⟨x,w,hw,hl⟩ := short_literal_to_walk G F p pl pn pe g
      (by
        intro x hx y hy hh
        obtain ⟨x',hxe⟩ := hx
        obtain ⟨y',hye⟩ := hy
        exact hi x (edge_left_mem_flat F x x' hxe) y (edge_left_mem_flat F y y' hye) hh) hge
    refine ⟨x,w,hw,?_⟩
    rw [hl]
    simpa [Overlap.cutoffs348] using hp

#print axioms hex_pair_proper_or_348
end ChartGates

namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem HexDiskData.toIncidence_of_girth5_no8 {G : SimpleGraph V} {ring : I→List V}
    (h : HexDiskData G.Adj ring) (hd : DegreeAtMostThree G.Adj)
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5 ≤ w.length)
    (no8 : ∀ u (w : G.Walk u u), w.IsCycle → w.length ≠ 8) :
    HexIncidence G.Adj ring := by
  refine ⟨h.simple,h.oppositeSide,?_,h.diskWedges,h.sideMultiplicity,h.adjacency⟩
  intro i j hne hi hj
  have hx : [i,j].Nodup := by simp [hne]
  have all6 : ∀ k∈[i,j], (ring k).length=6 := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have H := hex_pair_proper_or_348 G hd (ring i) (ring j) hi hj
    (h.simple i hi) (h.simple j hj) (h.diskWedges [i,j] hx all6)
    (by
      intro p hp a b he
      rcases List.mem_map.mp (show p∈[i,j].map ring from hp) with ⟨k,_,rfl⟩
      exact h.adjacency k a b he)
  exact H.resolve_right (by
    rintro ⟨u,w,hw,hlen⟩
    have ge := girth u w hw
    have n8 := no8 u w hw
    omega)

#print axioms HexDiskData.toIncidence_of_girth5_no8
end ChartGates

