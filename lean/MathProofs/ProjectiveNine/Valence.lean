import MathProofs.ProjectiveNine.Shrink

namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V] [Fintype F]
  {M : Frame F V}

namespace Obstruction
variable (o : Obstruction M)
include o

/-- Count non-triangular sectors at a vertex before shrinking. -/
theorem valence (s : M.Node) (x : V) (h : x ∈ s.val) :
    (univ.filter fun f : M.Kept => x ∈ M.rim f).card = if s.val.card = 1 then 3 else 2 := by
  have count : (univ.filter fun f : M.Kept => x ∈ M.rim f).card =
      ((M.star x).filter fun f => (M.rim f).card ≠ 3).card := by
    apply card_bij fun f _ => f.val
    · intro f hf
      exact mem_filter.mpr ⟨M.inc.mpr (mem_filter.mp hf).2,f.property⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro f hf
      obtain ⟨u,v⟩ := mem_filter.mp hf
      exact ⟨⟨f,v⟩,mem_filter.mpr ⟨mem_univ _,M.inc.mp u⟩,rfl⟩
  rw [count]
  rcases s.property with ⟨y,out,e⟩|⟨g,t,e⟩
  · rw [e] at h ⊢
    obtain rfl := mem_singleton.mp h
    rw [filter_true_of_mem (fun _ hf => out _ (M.inc.mp hf)),M.cubic]
    simp
  · rw [e] at h ⊢
    have eq : ((M.star x).filter fun f => (M.rim f).card ≠ 3) = (M.star x).erase g := by
      ext f
      rw [mem_filter,mem_erase]
      exact ⟨fun a => ⟨fun r => a.2 (r.symm ▸ t),a.1⟩,
        fun a => ⟨a.2,fun q => a.1 (o.separate q t (M.inc.mp a.2) h)⟩⟩
    rw [eq,card_erase_of_mem (M.inc.mpr h),M.cubic,t]
    decide

/-- A triangle contributes six surviving incidences, two per new sector. -/
theorem cubic (s : M.Node) : (M.sectorsAt s).card = 3 := by
  have a := calc
    ∑ f : M.Kept, (s.val ∩ M.rim f).card =
        ∑ x ∈ s.val, (univ.filter fun f : M.Kept => x ∈ M.rim f).card := by
          simp only [← filter_mem_eq_inter,card_filter]
          rw [sum_comm]
    _ = ∑ _x ∈ s.val, if s.val.card = 1 then 3 else 2 :=
      sum_congr rfl (fun x h => o.valence s x h)
  have b (f : M.Kept) : (s.val ∩ M.rim f).card =
      if s ∈ M.border f then (if s.val.card = 1 then 1 else 2) else 0 := by
    split
    · exact o.overlap _ _ (by assumption)
    · rw [not_nonempty_iff_eq_empty.mp (mt o.hit.mpr (by assumption))]
      rfl
  simp_rw [b] at a
  rw [← sum_filter] at a
  change (∑ _f ∈ M.sectorsAt s, if s.val.card = 1 then 1 else 2) = _ at a
  rcases M.either s with u|u <;> simp [u] at a <;> omega

omit [Fintype F] in
theorem noParallel {s t : M.Node} {f g h : M.Kept} (a : f ≠ g) (b : f ≠ h) (c : g ≠ h)
    (sf : s ∈ M.border f) (sg : s ∈ M.border g) (sh : s ∈ M.border h)
    (tf : t ∈ M.border f) (tg : t ∈ M.border g) (th : t ∈ M.border h) : s = t := by
  by_contra n
  obtain ⟨x,y,l,r,e,xf,xg,yf,yg⟩ := o.liftEdge n a sf sg tf tg
  obtain ⟨u,v,l',r',e',_,uh,_,vh⟩ := o.liftEdge n b sf sh tf th
  obtain ⟨rfl,rfl⟩ := o.parallel e e' (l.trans l'.symm) (r.trans r'.symm)
    (by rw [l,r]; exact n)
  exact e.1 (M.proper (mt Subtype.ext a) (mt Subtype.ext b) (mt Subtype.ext c)
    xf xg uh yf yg vh)

/-- The new faces are the old non-triangular ones, with the image of
their actual vertex sets as rims. -/
noncomputable def core : Frame M.Kept M.Node where
  rim := M.border
  star := M.sectorsAt
  inc := by simp [Frame.sectorsAt]
  cubic := o.cubic
  meet := o.common
  proper := o.noParallel
  length := o.minBorder

theorem projected {x y} (e : M.Adj x y) (n : M.node x ≠ M.node y) :
    o.core.Adj (M.node x) (M.node y) := by
  obtain ⟨f,g,d,xf,xg,yf,yg⟩ := o.external e n
  exact ⟨n,f,g,d,mem_image_of_mem _ xf,mem_image_of_mem _ xg,
    mem_image_of_mem _ yf,mem_image_of_mem _ yg⟩

theorem connected : o.core.Cellular := by
  intro f B sub b adj
  let A := (M.rim f).filter fun v => M.node v ∈ B
  have a : A.Nonempty := by
    obtain ⟨s,hs⟩ := b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hs)
    exact ⟨x,mem_filter.mpr ⟨hx,hs⟩⟩
  have t : A = M.rim f := by
    apply o.cellular f A (filter_subset _ _) a
    intro x hx y hy e
    obtain ⟨xf,xb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hy,?_⟩
    by_cases n : M.node x = M.node y
    · exact n ▸ xb
    exact adj _ xb _ (mem_image_of_mem _ hy) (o.projected e n)
  apply Subset.antisymm sub
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  exact (mem_filter.mp (show x ∈ A by rw [t]; exact hx)).2

end Obstruction
end ProjectiveNine
