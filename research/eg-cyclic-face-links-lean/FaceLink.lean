
import HeptagonTree

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem walkEdge_of_getElem_succ (L : List V) (i : ℕ) (h : i+1<L.length) :
    walkEdge L (Sym2.mk L[i] L[i+1]) := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    cases L with
    | nil => simp at h
    | cons b R =>
      cases i with
      | zero => exact Or.inl rfl
      | succ j =>
        apply Or.inr
        exact ih j (by simp only [List.length_cons] at h ⊢; omega)

theorem cycle_get_boundary_edge {L : List V} (k : ℕ) (hL : L.length=k+3) :
    ∀ i : Fin (k+3),
      cyclicEdge L (Sym2.mk (L.get (Fin.cast hL.symm i))
        (L.get (Fin.cast hL.symm (finRotate (k+3) i)))) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]
    apply Or.inr
    refine ⟨L.get (Fin.cast hL.symm (Fin.last (k+2))),?_,
      L.get (Fin.cast hL.symm 0),?_,rfl⟩
    · rw [Option.mem_def,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      congr 1
      have hidx : L.length-1=k+2 := by omega
      simp only [List.get_eq_getElem,Fin.val_cast,Fin.val_last]
      congr
    · rw [Option.mem_def,List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      rfl
  · have he := finRotate_of_lt j.isLt
    change finRotate (k+3) j.castSucc = _ at he
    rw [he]
    apply Or.inl
    exact walkEdge_of_getElem_succ L j.val (by have hj:=j.isLt; omega)

theorem rotate_edge_injective {L : List V} (k : ℕ) (hL : L.length=k+3)
    (hnd : L.Nodup) :
    Function.Injective (fun i : Fin (k+3) =>
      Sym2.mk (L.get (Fin.cast hL.symm i))
        (L.get (Fin.cast hL.symm (finRotate (k+3) i)))) := by
  let v (i : Fin (k+3)) := L.get (Fin.cast hL.symm i)
  let ρ := finRotate (k+3)
  have hv : Function.Injective v := fun _ _ h => Fin.cast_injective _
    (List.nodup_iff_injective_get.mp hnd h)
  intro i j he
  change Sym2.mk (v i) (v (ρ i)) = Sym2.mk (v j) (v (ρ j)) at he
  rcases Sym2.eq_iff.mp he with hh|hh
  · exact hv hh.1
  · have hij := hv hh.1
    have hji := hv hh.2
    have hp : ρ.symm i = j := by
      rw [hij,Equiv.symm_apply_apply]
    exact False.elim (prev_ne_next k i (hp.trans hji.symm))

end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

def faceVertex (F : CubicFaceSystem G ι) (f : ι) {k : ℕ}
    (hL : (F.word f).length=k+3) (i : Fin (k+3)) : V :=
  (F.word f).get (Fin.cast hL.symm i)

/-- The edge-indexed link of a literal simple facial word. -/
structure FaceLink (F : CubicFaceSystem G ι) (f : ι) {k : ℕ}
    (hL : (F.word f).length=k+3) where
  neighbor : Fin (k+3) ↪ ι
  distinct : ∀ i, f ≠ neighbor i
  use_iff : ∀ i g, faceUses (F.word g)
    (faceVertex F f hL i) (faceVertex F f hL (finRotate (k+3) i)) ↔
      g=f ∨ g=neighbor i
  exactMeet : ∀ i, meetExactly (F.word f) (F.word (neighbor i))
    (faceVertex F f hL i) (faceVertex F f hL (finRotate (k+3) i))
  consecutive : ∀ i, F.DualAdjacent (neighbor i) (neighbor (finRotate (k+3) i))

theorem CubicFaceSystem.face_link (F : CubicFaceSystem G ι) (f : ι) {k : ℕ}
    (hL : (F.word f).length=k+3) : Nonempty (FaceLink F f hL) := by
  let v := faceVertex F f hL
  let ρ := finRotate (k+3)
  have faceE (i : Fin (k+3)) : faceUses (F.word f) (v i) (v (ρ i)) :=
    faceUses_of_cyclicEdge (F.cycle f).1 (cycle_get_boundary_edge k hL i)
  have hAdj (i : Fin (k+3)) : G.Adj (v i) (v (ρ i)) := by
    obtain ⟨b,hb⟩ := faceE i
    exact (sector_adjacency G (F.cycle f) hb).1
  have chooseN (i : Fin (k+3)) :
      ∃ g, f≠g ∧ ∀ h, faceUses (F.word h) (v i) (v (ρ i)) ↔ h=f ∨ h=g := by
    obtain ⟨p,q,hpq,he⟩ := F.edge_two_faces (hAdj i)
    rcases (he f).mp (faceE i) with e|e
    · refine ⟨q,fun z => hpq (e.symm.trans z),?_⟩
      intro t
      simpa only [e] using he t
    · refine ⟨p,fun z => hpq (z.symm.trans e),?_⟩
      intro t
      rw [he t,e]
      exact or_comm
  choose g hg hu using chooseN
  have hG (i : Fin (k+3)) : faceUses (F.word (g i)) (v i) (v (ρ i)) :=
    (hu i (g i)).mpr (Or.inr rfl)
  have hMeet (i : Fin (k+3)) :
      meetExactly (F.word f) (F.word (g i)) (v i) (v (ρ i)) :=
    F.shared_edge_intersection (hg i) (faceE i) (hG i)
  have hgi : Function.Injective g := by
    intro i j e
    apply rotate_edge_injective k hL (F.cycle f).2.1
    change Sym2.mk (v i) (v (ρ i)) = Sym2.mk (v j) (v (ρ j))
    obtain ⟨b,hb⟩ := hG j
    have hT := sector_vertices G (F.cycle (g j)) hb
    have vmem (i : Fin (k+3)) : v i ∈ F.word f := List.get_mem ..
    have hA := (hMeet i (v j)).mp ⟨vmem j,e.symm ▸ hT.1⟩
    have hB := (hMeet i (v (ρ j))).mp ⟨vmem (ρ j),e.symm ▸ hT.2.1⟩
    have hne : v j ≠ v (ρ j) := by
      intro he
      exact G.loopless.irrefl _ (he ▸ hAdj j)
    apply Sym2.eq_iff.mpr
    rcases hA with ha|ha <;> rcases hB with hb'|hb'
    · exact False.elim (hne (ha.trans hb'.symm))
    · exact Or.inl ⟨ha.symm,hb'.symm⟩
    · exact Or.inr ⟨hb'.symm,ha.symm⟩
    · exact False.elim (hne (ha.trans hb'.symm))
  refine ⟨⟨⟨g,hgi⟩,hg,hu,hMeet,?_⟩⟩
  intro i
  obtain ⟨p,hp⟩ := hG i
  obtain ⟨q,hq⟩ := hG (ρ i)
  have hi := (sector_vertices G (F.cycle (g i)) hp).2.1
  have hj := (sector_vertices G (F.cycle (g (ρ i))) hq).1
  have hne : g i ≠ g (ρ i) := by
    intro he
    have ee := hgi he
    exact G.loopless.irrefl _ (ee.symm ▸ hAdj i)
  exact F.touch_dual hne hi hj

def FaceLink.word {F : CubicFaceSystem G ι} {f : ι} {k : ℕ}
    {hL : (F.word f).length=k+3} (L : FaceLink F f hL) : List ι :=
  List.ofFn L.neighbor

theorem FaceLink.word_nodup {F : CubicFaceSystem G ι} {f : ι} {k : ℕ}
    {hL : (F.word f).length=k+3} (L : FaceLink F f hL) :
    L.word.Nodup ∧ L.word.length=(F.word f).length := by
  exact ⟨List.nodup_ofFn.mpr L.neighbor.injective,by simp [FaceLink.word,hL]⟩

#print axioms CubicFaceSystem.face_link
#print axioms FaceLink.word_nodup
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem two_step_orbit_nine :
    ∀ i j : Fin 9, ∃ k : Fin 9, ((fun x : Fin 9 => x+2)^[k.val]) i = j := by
  decide

/-- A +2-closed subset of a nine-cycle is empty or full. -/
theorem nine_step_two_full {A : Fin 9 → Prop}
    (hstep : ∀ i, A i → A (i+2)) {i : Fin 9} (hi : A i) : ∀ j, A j := by
  have hh : ∀ k : ℕ, A (((fun x : Fin 9 => x+2)^[k]) i) := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro j
  obtain ⟨k,hk⟩ := two_step_orbit_nine i j
  exact hk ▸ hh k.val

theorem nine_step_two_no_singleton {A : Fin 9 → Prop}
    (hstep : ∀ i, A i → A (i+2)) :
    ¬ ∃ i, A i ∧ ∀ j, A j → j=i := by
  rintro ⟨i,hi,hOnly⟩
  have hn : i+1 ≠ i := by
    have hp : ∀ i : Fin 9, i+1≠i := by decide
    exact hp i
  exact hn (hOnly (i+1) (nine_step_two_full hstep hi _))

/-- A length-nine face link with a type propagating by +2 cannot
have that type at one slot and a different type at any slot. -/
theorem FaceLink.nine_propagation_no_exception {F : CubicFaceSystem G ι} {f : ι}
    {hL : (F.word f).length=6+3} (L : FaceLink F f hL) {A : ι → Prop}
    (hstep : ∀ i, A (L.neighbor i) → A (L.neighbor (i+2))) :
    ¬ ((∃ i, A (L.neighbor i)) ∧ ∃ j, ¬ A (L.neighbor j)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  exact hj (nine_step_two_full hstep hi j)

#print axioms two_step_orbit_nine
#print axioms nine_step_two_no_singleton
#print axioms FaceLink.nine_propagation_no_exception
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

theorem cycle_boundary_edge_complete {L : List V} (k : ℕ) (hL : L.length=k+3)
    {e : Sym2 V} (h : cyclicEdge L e) :
    ∃ i : Fin (k+3), Sym2.mk (L.get (Fin.cast hL.symm i))
      (L.get (Fin.cast hL.symm (finRotate (k+3) i))) = e := by
  rcases h with h|h
  · obtain ⟨U,T,x,y,hEq,he⟩ := walkEdge_split_witness h
    have hU : U.length<k+2 := by
      rw [hEq] at hL
      simp only [List.length_append,List.length_cons] at hL
      omega
    subst L
    let i : Fin (k+3) := ⟨U.length,by omega⟩
    refine ⟨i,?_⟩
    have hRot := finRotate_of_lt hU
    change finRotate (k+3) i = _ at hRot
    rw [hRot]
    have getX : (U++x::y::T).get (Fin.cast hL.symm i)=x := by
      have hh : U.length < (U++x::y::T).length := by omega
      change (U++x::y::T)[U.length]'hh = x
      simp only [List.getElem_append_right (by rfl),Nat.sub_self,List.getElem_cons_zero]
    have getY : (U++x::y::T).get (Fin.cast hL.symm ⟨U.length+1,by omega⟩)=y := by
      have hh : U.length+1<(U++x::y::T).length := by omega
      change (U++x::y::T)[U.length+1]'hh = y
      have hz : U.length+1-U.length=1 := by omega
      simp only [List.getElem_append_right (as:=U) (bs:=x::y::T) (show U.length≤U.length+1 by omega),hz,List.getElem_cons_succ,List.getElem_cons_zero]
    rw [getX,getY]
    exact he
  · obtain ⟨x,hx,y,hy,he⟩ := h
    refine ⟨Fin.last (k+2),?_⟩
    rw [finRotate_last]
    have lastX : L.get (Fin.cast hL.symm (Fin.last (k+2)))=x := by
      rw [Option.mem_def,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hx
      have hx' := Option.some.inj hx
      have hidx : L.length-1=k+2 := by omega
      simpa only [List.get_eq_getElem,Fin.val_cast,Fin.val_last,hidx] using hx'
    have firstY : L.get (Fin.cast hL.symm (0:Fin (k+3)))=y := by
      rw [Option.mem_def,List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hy
      exact Option.some.inj hy
    rw [lastX,firstY]
    exact he

theorem FaceLink.contains_iff_dual {F : CubicFaceSystem G ι} {f : ι} {k : ℕ}
    {hL : (F.word f).length=k+3} (L : FaceLink F f hL) (g : ι) :
    g ∈ L.word ↔ F.DualAdjacent f g := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    subst g
    have hf := faceUses_of_cyclicEdge (F.cycle f).1 (cycle_get_boundary_edge k hL i)
    have hg := (L.use_iff i (L.neighbor i)).mpr (Or.inr rfl)
    exact ⟨L.distinct i,_,_,hf,hg⟩
  · rintro ⟨hne,a,b,hf,hg⟩
    have hh := cyclicEdge_of_faceUses hf
    obtain ⟨i,hi⟩ := cycle_boundary_edge_complete k hL hh
    have cg := cyclicEdge_of_faceUses hg
    rw [← hi] at cg
    have cg' := faceUses_of_cyclicEdge (F.cycle g).1 cg
    have he := ((L.use_iff i g).mp cg').resolve_left hne.symm
    exact List.mem_ofFn.mpr ⟨i,he.symm⟩

theorem nine_step_two_forbids_nonempty {H : Fin 9 → Prop}
    (hplus : ∀ i, H i → H (i+2)) (hsep : ∀ i, H i → ¬ H (i+1)) :
    ¬ ∃ i, H i := by
  rintro ⟨i,hi⟩
  exact hsep i hi (nine_step_two_full hplus hi (i+1))


theorem FaceLink.cyclic_word {F : CubicFaceSystem G ι} {f : ι} {k : ℕ}
    {hL : (F.word f).length=k+3} (L : FaceLink F f hL) :
    CycleWord F.DualAdjacent L.word := by
  rw [FaceLink.word,List.ofFn_eq_map]
  have hC := indexed_word k (fun i j => F.DualAdjacent (L.neighbor i) (L.neighbor j)) L.consecutive
  exact cycleWord_map hC L.neighbor L.neighbor.injective (fun {_ _} h => h)

#print axioms FaceLink.contains_iff_dual
#print axioms FaceLink.cyclic_word
#print axioms nine_step_two_forbids_nonempty
end TriangleLift

