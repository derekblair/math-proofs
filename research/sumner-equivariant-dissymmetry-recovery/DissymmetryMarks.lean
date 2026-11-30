import CenterStep

open scoped Sym2
namespace SumnerSignedRoster
open SimpleGraph SumnerUnrooted
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev Mark (G : SimpleGraph V) := V ⊕ ↑G.edgeSet

def CentralDart [Fintype V] (d : G.Dart) : Prop :=
  d.fst ∈ peeledCenters G ∧ d.snd ∈ peeledCenters G

def VertexDart [Fintype V] (d : G.Dart) : Prop :=
  Toward G d.fst d.snd ∨ CentralDart d

def CenterMark [Fintype V] : Mark G → Prop
  | .inl v => peeledCenters G = {v}
  | .inr e => ∃ d : G.Dart, d.edge = e.val ∧ CentralDart d

def dartEdge (d : G.Dart) : ↑G.edgeSet := ⟨d.edge,d.edge_mem⟩

theorem central_symm [Fintype V] (d : G.Dart) : CentralDart d.symm ↔ CentralDart d :=
  and_comm

theorem toward_from_not_center [Fintype V] (tree : G.IsTree) {v w : V}
    (h : Toward G v w) : v ∉ peeledCenters G :=
  fun hc => edgeCut_side_diff tree h.1 (h.2 v hc).symm

theorem terminals_eq_pair [Fintype V] [DecidableEq V] (tree : G.IsTree) {v w : V}
    (hv : v ∈ peeledCenters G) (hw : w ∈ peeledCenters G) (hn : v ≠ w) :
    peeledCenters G = {v,w} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · exact (peeledCenters_connected_small tree).2.trans (by simp [hn])

theorem central_darts_eq_edge [Fintype V] (tree : G.IsTree) {d e : G.Dart}
    (hd : CentralDart d) (he : CentralDart e) : d.edge = e.edge := by
  classical
  have hd' := terminals_eq_pair tree hd.1 hd.2 d.fst_ne_snd
  have f : e.fst = d.fst ∨ e.fst = d.snd := by
    have := hd' ▸ he.1
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have s : e.snd = d.fst ∨ e.snd = d.snd := by
    have := hd' ▸ he.2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  change s(d.fst,d.snd) = s(e.fst,e.snd)
  exact Sym2.eq_iff.mpr (by rcases f with f|f <;> rcases s with s|s
                           <;> first | exact False.elim (e.fst_ne_snd (f.trans s.symm))
                                     | exact Or.inl ⟨f.symm,s.symm⟩
                                     | exact Or.inr ⟨s.symm,f.symm⟩)

theorem exists_dart_for_edge (e : ↑G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact ⟨⟨(a,b),he⟩,rfl⟩

theorem existsUnique_centerMark [Fintype V] (tree : G.IsTree) :
    ∃! m : Mark G, CenterMark m := by
  classical
  by_cases h : ∃ c, peeledCenters G = {c}
  · obtain ⟨c,hc⟩ := h
    refine ⟨.inl c,hc,?_⟩
    rintro (v|e) hm
    · have hv : peeledCenters G = {v} := hm
      exact congrArg Sum.inl (Finset.singleton_injective (hv.symm.trans hc))
    · obtain ⟨d,_,hd⟩ := hm
      have a := Finset.mem_singleton.mp (hc ▸ hd.1)
      have b := Finset.mem_singleton.mp (hc ▸ hd.2)
      exact False.elim (d.fst_ne_snd (a.trans b.symm))
  · obtain ⟨c,hc⟩ := peeledCenters_nonempty tree
    have other : ∃ d ∈ peeledCenters G, d ≠ c := by
      by_contra! hn
      apply h
      refine ⟨c,Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hc)⟩
      exact fun x hx => Finset.mem_singleton.mpr (hn x hx)
    obtain ⟨d,hd,hn⟩ := other
    let dart : G.Dart := ⟨(c,d),peeledCenters_adj tree hc hd hn.symm⟩
    refine ⟨.inr (dartEdge dart),⟨dart,rfl,hc,hd⟩,?_⟩
    rintro (v|e) hm
    · exact False.elim (h ⟨v,hm⟩)
    · obtain ⟨w,hw,hc'⟩ := hm
      exact congrArg Sum.inr (Subtype.ext (hw.symm.trans (central_darts_eq_edge tree hc' ⟨hc,hd⟩)))

noncomputable def centerMark [Fintype V] (tree : G.IsTree) : Mark G :=
  Classical.choose (existsUnique_centerMark tree)

theorem centerMark_spec [Fintype V] (tree : G.IsTree) : CenterMark (centerMark tree) :=
  (Classical.choose_spec (existsUnique_centerMark tree)).1

theorem centerMark_unique [Fintype V] (tree : G.IsTree) {m : Mark G} (h : CenterMark m) :
    m = centerMark tree :=
  (Classical.choose_spec (existsUnique_centerMark tree)).2 m h

theorem vertexDart_unique [Fintype V] (tree : G.IsTree) {d e : G.Dart}
    (hd : VertexDart d) (he : VertexDart e) (hf : d.fst = e.fst) : d = e := by
  classical
  apply Dart.ext
  apply Prod.ext hf
  rcases hd with hd|hd <;> rcases he with he|he
  · have dn := toward_from_not_center tree hd
    obtain ⟨w,_,hw⟩ := neighbor_toward_peeledCenters tree dn
    exact (hw d.snd hd).trans (hw e.snd (hf.symm ▸ he)).symm
  · exact False.elim (toward_from_not_center tree hd (hf.symm ▸ he.1))
  · exact False.elim (toward_from_not_center tree he (hf ▸ hd.1))
  · have hc := terminals_eq_pair tree hd.1 hd.2 d.fst_ne_snd
    have hn : e.snd ≠ d.fst := hf.symm ▸ e.snd_ne_fst
    have hm : e.snd ∈ ({d.fst,d.snd} : Finset V) := hc ▸ he.2
    exact ((Finset.mem_insert.mp hm).resolve_left hn |> Finset.mem_singleton.mp).symm

theorem vertexDart_or_reverse [Fintype V] (tree : G.IsTree) (d : G.Dart) :
    VertexDart d ∨ VertexDart d.symm := by
  rcases edge_toward_or_central tree d.adj with h|h|h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h.1)
  · exact Or.inr (Or.inl h.1)

noncomputable def fromDart [Fintype V] (d : G.Dart) : Mark G := by
  classical
  exact if VertexDart d then .inl d.fst else .inr (dartEdge d)

theorem fromDart_ne_center [Fintype V] (tree : G.IsTree) (d : G.Dart) :
    ¬ CenterMark (fromDart d) := by
  classical
  unfold fromDart
  split
  · next h =>
    intro hc
    change peeledCenters G = {d.fst} at hc
    have hv : d.fst ∈ peeledCenters G := hc.symm ▸ Finset.mem_singleton_self _
    rcases h with ht|ht
    · exact toward_from_not_center tree ht hv
    · exact d.snd_ne_fst (Finset.mem_singleton.mp (hc ▸ ht.2))
  · next h =>
    rintro ⟨e,he,hc⟩
    have eq := (dart_edge_eq_iff _ _).mp he
    apply h
    exact Or.inr (by rcases eq with rfl|rfl
                     · exact hc
                     · exact (central_symm d).mp hc)

theorem fromDart_injective [Fintype V] (tree : G.IsTree) :
    Function.Injective (fromDart (G := G)) := by
  classical
  intro d e h
  by_cases hd : VertexDart d <;> by_cases he : VertexDart e
  · simp only [fromDart, hd, he, if_true, Sum.inl.injEq] at h
    exact vertexDart_unique tree hd he h
  · simp [fromDart,hd,he] at h
  · simp [fromDart,hd,he] at h
  · simp only [fromDart,hd,he,if_false,Sum.inr.injEq] at h
    rcases (dart_edge_eq_iff _ _).mp (congrArg Subtype.val h) with eq|eq
    · exact eq
    · exact False.elim ((vertexDart_or_reverse tree e).elim he (fun h => hd (eq.symm ▸ h)))

theorem vertexDart_both_central [Fintype V] (tree : G.IsTree) {d : G.Dart}
    (h : VertexDart d) (k : VertexDart d.symm) : CentralDart d := by
  rcases edge_toward_or_central tree d.adj with hc|hl|hr
  · exact hc
  · rcases k with k|k
    · exact False.elim (hl.2 k)
    · exact (central_symm d).mp k
  · rcases h with h|h
    · exact False.elim (hr.2 h)
    · exact h

theorem mark_center_or_fromDart [Fintype V] (tree : G.IsTree) (m : Mark G) :
    CenterMark m ∨ ∃ d : G.Dart, fromDart d = m := by
  classical
  by_cases hc : CenterMark m
  · exact Or.inl hc
  right
  rcases m with v|e
  · by_cases hv : v ∈ peeledCenters G
    · have other : ∃ u ∈ peeledCenters G, u ≠ v := by
        by_contra! hn
        apply hc
        refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hv)
        exact fun w hw => Finset.mem_singleton.mpr (hn w hw)
      obtain ⟨u,hu,huv⟩ := other
      let d : G.Dart := ⟨(v,u),peeledCenters_adj tree hv hu huv.symm⟩
      have hd : VertexDart d := Or.inr ⟨hv,hu⟩
      exact ⟨d,by simp [fromDart,hd,d]⟩
    · obtain ⟨w,hw,_⟩ := neighbor_toward_peeledCenters tree hv
      let d : G.Dart := ⟨(v,w),hw.1⟩
      have hd : VertexDart d := Or.inl hw
      exact ⟨d,by simp [fromDart,hd,d]⟩
  · obtain ⟨d,hd⟩ := exists_dart_for_edge e
    by_cases h : VertexDart d
    · have hn : ¬ VertexDart d.symm := fun hs => hc ⟨d,hd,vertexDart_both_central tree h hs⟩
      refine ⟨d.symm,?_⟩
      simp only [fromDart,hn,if_false,Sum.inr.injEq]
      apply Subtype.ext
      exact d.edge_symm.trans hd
    · refine ⟨d,?_⟩
      simp only [fromDart,h,if_false,Sum.inr.injEq]
      exact Subtype.ext hd

noncomputable def expandMark [Fintype V] (tree : G.IsTree) : Option G.Dart → Mark G
  | none => centerMark tree
  | some d => fromDart d

theorem expandMark_bijective [Fintype V] (tree : G.IsTree) :
    Function.Bijective (expandMark tree) := by
  constructor
  · intro a b h
    rcases a with _|d <;> rcases b with _|e
    · rfl
    · change centerMark tree = fromDart e at h
      exact False.elim (fromDart_ne_center tree e (h ▸ centerMark_spec tree))
    · change fromDart d = centerMark tree at h
      exact False.elim (fromDart_ne_center tree d (h.symm ▸ centerMark_spec tree))
    · exact congrArg some (fromDart_injective tree h)
  · intro m
    rcases mark_center_or_fromDart tree m with hc|⟨d,hd⟩
    · exact ⟨none,(centerMark_unique tree hc).symm⟩
    · exact ⟨some d,hd⟩

noncomputable def dissymmetryMarks [Fintype V] (tree : G.IsTree) : Option G.Dart ≃ Mark G :=
  Equiv.ofBijective (expandMark tree) (expandMark_bijective tree)

def mapDart (F : G ≃g H) (d : G.Dart) : H.Dart :=
  ⟨(F d.fst,F d.snd),F.map_rel_iff.mpr d.adj⟩

def mapEdge (F : G ≃g H) (e : ↑G.edgeSet) : ↑H.edgeSet :=
  ⟨Sym2.map F e.val,by
    obtain ⟨d,hd⟩ := exists_dart_for_edge e
    rw [← hd]
    exact (mapDart F d).edge_mem⟩

def mapMark (F : G ≃g H) : Mark G → Mark H :=
  Sum.map F (mapEdge F)

theorem dartEdge_map (F : G ≃g H) (d : G.Dart) :
    mapEdge F (dartEdge d) = dartEdge (mapDart F d) := rfl

theorem centralDart_map [Fintype V] [Fintype W] (F : G ≃g H) (d : G.Dart) :
    CentralDart d ↔ CentralDart (mapDart F d) :=
  and_congr (peeledCenters_iso F _) (peeledCenters_iso F _)

theorem vertexDart_map [Fintype V] [Fintype W] (F : G ≃g H) (d : G.Dart) :
    VertexDart d ↔ VertexDart (mapDart F d) :=
  or_congr (toward_iso F _ _) (centralDart_map F d)

theorem fromDart_map [Fintype V] [Fintype W] (F : G ≃g H) (d : G.Dart) :
    fromDart (mapDart F d) = mapMark F (fromDart d) := by
  classical
  by_cases h : VertexDart d
  · have h' := (vertexDart_map F d).mp h
    rw [fromDart, if_pos h', fromDart, if_pos h]
    rfl
  · have h' : ¬ VertexDart (mapDart F d) := fun hi => h ((vertexDart_map F d).mpr hi)
    rw [fromDart, if_neg h', fromDart, if_neg h]
    exact congrArg Sum.inr (dartEdge_map F d).symm

theorem CenterMark_map [Fintype V] [Fintype W] (F : G ≃g H) {m : Mark G}
    (hm : CenterMark m) : CenterMark (mapMark F m) := by
  classical
  rcases m with v|e
  · change peeledCenters G = {v} at hm
    change peeledCenters H = {F v}
    ext b
    obtain ⟨a,rfl⟩ := F.surjective b
    rw [← peeledCenters_iso F a,hm,Finset.mem_singleton,Finset.mem_singleton,F.injective.eq_iff]
  · obtain ⟨d,hd,hc⟩ := hm
    refine ⟨mapDart F d, ?_, (centralDart_map F d).mp hc⟩
    change Sym2.map F d.edge = Sym2.map F e.val
    rw [hd]

theorem expandMark_natural [Fintype V] [Fintype W]
    (F : G ≃g H) (tree : G.IsTree) (tree' : H.IsTree) (m : Option G.Dart) :
    expandMark tree' (m.map (mapDart F)) = mapMark F (expandMark tree m) := by
  cases m with
  | none => exact (centerMark_unique tree' (CenterMark_map F (centerMark_spec tree))).symm
  | some d => exact fromDart_map F d

theorem dissymmetryMarks_inverse_natural [Fintype V] [Fintype W]
    (F : G ≃g H) (tree : G.IsTree) (tree' : H.IsTree) (m : Mark G) :
    (dissymmetryMarks tree').symm (mapMark F m) =
      ((dissymmetryMarks tree).symm m).map (mapDart F) := by
  apply (dissymmetryMarks tree').injective
  rw [Equiv.apply_symm_apply]
  have h := expandMark_natural F tree tree' ((dissymmetryMarks tree).symm m)
  change (dissymmetryMarks tree') _ = mapMark F ((dissymmetryMarks tree) _) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem central_dart_receipts [Fintype V] (tree : G.IsTree) (d : G.Dart) (hc : CentralDart d) :
    (dissymmetryMarks tree).symm (.inl d.fst) = some d ∧
    (dissymmetryMarks tree).symm (.inl d.snd) = some d.symm ∧
    (dissymmetryMarks tree).symm (.inr (dartEdge d)) = none := by
  classical
  have first (q : G.Dart) (hq : CentralDart q) :
      (dissymmetryMarks tree).symm (.inl q.fst) = some q := by
    apply (dissymmetryMarks tree).injective
    rw [Equiv.apply_symm_apply]
    change _ = fromDart q
    simp [fromDart,show VertexDart q from Or.inr hq]
  refine ⟨first d hc,first d.symm ((central_symm d).mpr hc),?_⟩
  apply (dissymmetryMarks tree).injective
  rw [Equiv.apply_symm_apply]
  exact centerMark_unique tree ⟨d,rfl,hc⟩

#print axioms dissymmetryMarks
#print axioms expandMark_natural
#print axioms dissymmetryMarks_inverse_natural
#print axioms central_dart_receipts
end SumnerSignedRoster
