import URMRestriction
import MathProofs.URMTreewidth.Kotzig

namespace URMPortEncoding
open URMTreewidth Finset Relation
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : V → V → Prop} {p : V → V}

private theorem edge_unique (h : UniqueMate G p) (H : SimpleGraph V)
    (adj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ G x y) :
    IsUniquelyRestricted H (univ.image fun x => s(x,p x)) := by
  let M := univ.image fun x => s(x,p x)
  have incident {e : Sym2 V} (he : e ∈ M) {v : V} (hv : v ∈ e) : e = s(v,p v) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rfl
    · rw [h.1.inv, Sym2.eq_swap]
  constructor
  · constructor
    · intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact H.mem_edgeSet.mpr ((adj _ _).mpr ⟨(h.1.ne x).symm,h.1.edge x⟩)
    · intro e he f hf ne v hv hw
      exact ne ((incident he hv).trans (incident hf hw).symm)
  · intro N hn
    have full (x : V) : x ∈ satVerts N := by
      rw [hn.2]
      exact mem_satVerts.mpr ⟨_,mem_image.mpr ⟨x,mem_univ _,rfl⟩,by simp⟩
    choose q hq using fun x => hn.1.exists_partner (full x)
    have matchQ : URMCliquePorts.IsMatching G q := by
      refine ⟨?_,fun x => (hq x).2,fun x => ((adj _ _).mp (hn.1.adj (hq x).1)).2⟩
      intro x
      exact hn.1.partner_unique (hq (q x)).1 (Sym2.eq_swap ▸ (hq x).1)
    have eq := h.2 q matchQ
    subst q
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro he
        exact mem_image.mpr ⟨x,mem_univ _,by rw [hn.1.partner_unique he (hq x).1]⟩
      · intro he
        rw [incident he (v := x) (by simp)]
        exact (hq x).1

/-- Convert Kotzig's deletion witness to a hereditary one-edge cut.
Removing loops preserves all perfect mate maps and all cut edges. -/
theorem bridges_of_unique (h : UniqueMate G p) (sym : ∀ ⦃x y⦄, G x y → G y x) :
    Bridges G p := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ G x y
    symm := ⟨fun _ _ e => ⟨e.1.symm,sym e.2⟩⟩
    loopless := ⟨fun _ e => e.1 rfl⟩ }
  have full := edge_unique h H (fun _ _ => Iff.rfl)
  intro X ne closed
  let M := X.toFinset.image fun x => s(x,p x)
  have restricted : IsUniquelyRestricted H M := full.subset (image_mono _ (subset_univ _))
  have sat (x) : x ∈ satVerts M ↔ x ∈ X := by
    rw [mem_satVerts]
    constructor
    · rintro ⟨e,he,hx⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      have k := Set.mem_toFinset.mp hz
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact k
      · exact closed _ k
    · intro hx
      exact ⟨s(x,p x),mem_image.mpr ⟨x,Set.mem_toFinset.mpr hx,rfl⟩,by simp⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨e,he,u,v,rfl,hu,hv,_,cut⟩ :=
    kotzig_bridge ⟨restricted.1,rfl⟩ restricted.2 ⟨z,(sat z).mpr hz⟩
  have uv : v = p u := restricted.1.partner_unique he
    (mem_image.mpr ⟨u,Set.mem_toFinset.mpr ((sat u).mp hu),rfl⟩)
  subst v
  let reach := ReflTransGen (SubStep H (satVerts M) s(u,p u)) u
  refine ⟨{x | x ∈ X ∧ reach x},fun _ hx => hx.1,u,⟨(sat u).mp hu,.refl⟩,
    fun k => cut k.2,?_⟩
  intro x hx y out hy edge
  have xy : x ≠ y := fun eq => out (eq ▸ hx)
  have same : s(x,y) = s(u,p u) := by
    by_contra diff
    exact out ⟨hy,hx.2.tail ⟨(sat x).mpr hx.1,(sat y).mpr hy,⟨xy,edge⟩,diff⟩⟩
  rcases Sym2.eq_iff.mp same with ok | ⟨ex,_⟩
  · exact ok
  · subst x
    exact (cut hx.2).elim

end URMPortEncoding
