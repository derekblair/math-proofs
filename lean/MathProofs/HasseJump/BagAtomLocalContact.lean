import MathProofs.HasseJump.BagAtomLocalHull

/-! # Choosing a contact without spending another exception

With at least two exterior neighbors a cut erasing every one
cannot also erase a point of the connecting set. The whole
connector and the exterior neighbors therefore fit one region.
With fewer exterior neighbors a single contact suffices.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param Finset

variable {P : Poset} {D T E B : Finset (Fin P.code.N)}

theorem joint_contact (con : ConnectedSet (HasseAdj P.code.rel) D) (ne : D.Nonempty)
    (dis : Disjoint D E) (area : Together P E) (touch : Touches P D E) :
    ∃ T ⊆ D, T.Nonempty ∧ Touches P T E ∧ Together P (T ∪ E) := by
  obtain ⟨T,sub,nt,ct,ht,inside⟩ := local_contact con ne dis area touch
  by_cases few : E.card ≤ 1
  · have single : ∃ z ∈ T, ∀ y ∈ E, HasseAdj P.code.rel z y := by
      rcases E.eq_empty_or_nonempty with rfl | ⟨a,ma⟩
      · obtain ⟨z,mz⟩ := nt
        exact ⟨z,mz,by simp⟩
      obtain ⟨z,mz,e⟩ := ht a ma
      exact ⟨z,mz,fun y my => (card_le_one.mp few a ma y my) ▸ e⟩
    obtain ⟨z,mz,adj⟩ := single
    refine ⟨{z},singleton_subset_iff.mpr (sub mz),singleton_nonempty _,
      fun y my => ⟨z,mem_singleton_self _,adj y my⟩,?_⟩
    rw [singleton_union]
    exact inside z mz
  refine ⟨T,sub,nt,ht,?_⟩
  intro c hc
  by_cases live : ∃ a ∈ E, a.val ∉ c
  · obtain ⟨a,ma,na⟩ := live
    have step (x) (mx : x ∈ T ∪ E) (nx : x.val ∉ c) :
        Slices.label P c x.val = Slices.label P c a.val := by
      rcases mem_union.mp mx with m | m
      · exact inside x m c hc x (mem_insert_self _ _) nx a (mem_insert_of_mem ma) na
      exact area c hc x m nx a ma na
    exact fun x mx nx y my ny => (step x mx nx).trans (step y my ny).symm
  push Not at live
  have outside (x) (mx : x ∈ T) : x.val ∉ c := by
    intro inC
    have le := cut_card hc (insert x E) (by
      intro y my
      rcases mem_insert.mp my with rfl | m
      · exact inC
      exact live y m)
    rw [card_insert_of_notMem (disjoint_left.mp dis (sub mx))] at le
    omega
  intro x mx nx y my ny
  have tx := (mem_union.mp mx).resolve_right (fun m => nx (live x m))
  have ty := (mem_union.mp my).resolve_right (fun m => ny (live y m))
  refine ct (fun z => Slices.label P c x.val = Slices.label P c z.val)
    ⟨x,tx,rfl⟩ ?_ y ty
  intro u mu v mv eq e
  exact eq.trans (same_label P (outside u mu) (outside v mv) (e.elim id Or.symm))

theorem advance (ok : Ready P B) (eb : E ⊆ B)
    (con : ConnectedSet (HasseAdj P.code.rel) D) (ne : D.Nonempty)
    (dis : Disjoint D E) (touch : Touches P D E) :
    ∃ z ∈ D, Ready P (insert z E) := by
  obtain ⟨T,sub,nt,ht,joint⟩ := joint_contact con ne dis (ok.1.subset eb) touch
  obtain ⟨C,sz,cov,one⟩ := prepare ok eb subset_union_right joint
  have choose : ∃ z ∈ T, Almost (insert z E) C := by
    by_cases loss : ∃ x ∈ E, x ∉ C
    · obtain ⟨x,mx,nx⟩ := loss
      obtain ⟨z,mz,edge⟩ := ht x mx
      have hit := (cov.1 x (mem_union_right _ mx) z (Or.symm edge)).resolve_left nx
      have old (y) (my : y ∈ insert z E) (ny : y ∉ C) : y ∈ E :=
        (mem_insert.mp my).resolve_left (fun e => ny (e.symm ▸ hit))
      exact ⟨z,mz,fun u mu nu v mv nv => one u (old u mu nu) nu v (old v mv nv) nv⟩
    push Not at loss
    obtain ⟨z,mz⟩ := nt
    have only (y) (my : y ∈ insert z E) (ny : y ∉ C) : y = z :=
      (mem_insert.mp my).resolve_right (fun m => ny (loss y m))
    exact ⟨z,mz,fun u mu nu v mv nv => (only u mu nu).trans (only v mv nv).symm⟩
  obtain ⟨z,mz,miss⟩ := choose
  have inc : insert z E ⊆ T ∪ E := insert_subset (mem_union_left _ mz) subset_union_right
  exact ⟨z,sub mz,joint.subset inc,C,sz,restrict_tight joint cov inc,miss⟩

end HasseJump.Frontier.Exact.Atoms.Incident
