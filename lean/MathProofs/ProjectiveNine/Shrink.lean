import MathProofs.ProjectiveNine.External
namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V]

namespace Frame
variable (M : Frame F V)

noncomputable def border (f : M.Kept) : Finset M.Node := (M.rim f).image M.node

noncomputable def sectorsAt [Fintype F] (s : M.Node) : Finset M.Kept :=
  univ.filter fun f => s ∈ M.border f

noncomputable def singletons [Fintype V] : Finset M.Node :=
  univ.filter fun s => s.val.card = 1

theorem either (s : M.Node) : s.val.card = 1 ∨ s.val.card = 3 := by
  rcases s.property with ⟨x,_,e⟩|⟨f,h,e⟩
  · simp [e]
  · simp [e,h]

theorem face_ne (f : M.Kept) {t} (h : (M.rim t).card = 3) : f.val ≠ t :=
  fun e => f.property (e.symm ▸ h)

end Frame

namespace Obstruction
variable {M : Frame F V} (o : Obstruction M)
include o

theorem hit {f : M.Kept} {s : M.Node} :
    s ∈ M.border f ↔ (s.val ∩ M.rim f).Nonempty := by
  simp only [Frame.border,mem_image,← o.mem,Finset.Nonempty,mem_inter,and_comm]

theorem overlap (f : M.Kept) (s : M.Node) (u : s ∈ M.border f) :
    (s.val ∩ M.rim f).card = if s.val.card = 1 then 1 else 2 := by
  obtain ⟨x,m⟩ := o.hit.mp u
  rcases s.property with ⟨y,_,e⟩|⟨t,h,e⟩
  · rw [e] at m ⊢
    simp only [mem_inter,mem_singleton] at m
    simp [show y ∈ M.rim f from m.1 ▸ m.2]
  · rw [e] at m ⊢
    obtain ⟨z,n,r⟩ := M.meet (M.face_ne f h).symm (mem_inter.mp m).1 (mem_inter.mp m).2
    simp [r,h,n]

theorem budget (f : M.Kept) :
    (M.rim f).card = ∑ s ∈ M.border f, if s.val.card = 1 then 1 else 2 := by
  have h := sum_fiberwise_of_maps_to (s := M.rim f) (t := M.border f)
    (g := M.node) (fun x hx => mem_image_of_mem _ hx) (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  rw [← h]
  apply sum_congr rfl
  intro s hs
  rw [show ((M.rim f).filter fun x => M.node x = s) = s.val ∩ M.rim f by
    ext; simp [o.mem,and_comm]]
  exact o.overlap _ _ hs

theorem minBorder (f : M.Kept) : 3 ≤ (M.border f).card := by
  have l := o.long f
  have t : (M.rim f).card ≤ ∑ _s ∈ M.border f, 2 := by
    rw [o.budget]
    exact sum_le_sum fun _ _ => by split <;> decide
  simp at t
  omega

theorem shared {f g : M.Kept} {s : M.Node} (a : s ∈ M.border f) (b : s ∈ M.border g) :
    ∃ x ∈ s.val, x ∈ M.rim f ∧ x ∈ M.rim g := by
  have p := o.overlap f s a
  have q := o.overlap g s b
  have z := card_union_add_card_inter (s.val ∩ M.rim f) (s.val ∩ M.rim g)
  have c := card_le_card (show s.val ∩ M.rim f ∪ s.val ∩ M.rim g ⊆ s.val from
    union_subset inter_subset_left inter_subset_left)
  have h := M.either s
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (s.val ∩ M.rim f ∩ (s.val ∩ M.rim g)).card by
    split_ifs at p q <;> omega)
  simp only [mem_inter] at hx
  exact ⟨x,hx.1.1,hx.1.2,hx.2.2⟩

theorem common {f g : M.Kept} {s : M.Node} (d : f ≠ g)
    (u : s ∈ M.border f) (v : s ∈ M.border g) :
    ∃ t, s ≠ t ∧ M.border f ∩ M.border g = {s,t} := by
  obtain ⟨x,h,a,b⟩ := o.shared u v
  obtain ⟨y,n,e,r,l⟩ := M.opposite (mt Subtype.ext d) a b
  have ns := o.mem.mp h
  refine ⟨M.node y,ns ▸ o.outer d a b r l n,?_⟩
  ext w
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨z,j,k⟩ := o.shared p q
    have t := mem_inter.mpr k
    rw [e,mem_insert,mem_singleton] at t
    rw [← o.mem.mp j,← ns]
    rcases t with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨u,v⟩
    · exact ⟨mem_image_of_mem _ r,mem_image_of_mem _ l⟩

theorem liftEdge {f g : M.Kept} {s t : M.Node} (n : s ≠ t) (d : f ≠ g)
    (a : s ∈ M.border f) (b : s ∈ M.border g) (c : t ∈ M.border f) (k : t ∈ M.border g) :
    ∃ x y, M.node x = s ∧ M.node y = t ∧ M.Adj x y ∧
      x ∈ M.rim f ∧ x ∈ M.rim g ∧ y ∈ M.rim f ∧ y ∈ M.rim g := by
  obtain ⟨x,r,xf,xg⟩ := o.shared a b
  obtain ⟨y,l,yf,yg⟩ := o.shared c k
  have xs := o.mem.mp r
  have yt := o.mem.mp l
  have xy : x ≠ y := by rintro rfl; exact n (xs.symm.trans yt)
  exact ⟨x,y,xs,yt,⟨xy,_,_,mt Subtype.ext d,xf,xg,yf,yg⟩,xf,xg,yf,yg⟩

end Obstruction
end ProjectiveNine
