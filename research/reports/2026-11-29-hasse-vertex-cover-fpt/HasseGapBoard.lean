import HasseLabelCount
import HasseFixedCoreCount

/-! Keep the forced even slots and empty slot zero as well as
the ordinary odd gaps. This allows a single alphabet for the
entire vertex set and the same labeling argument for every slot. -/
namespace HasseCounting
open HasseFixedCoreCount HasseGapReconstruction

variable {K V : Type} {accept : K → V → Prop}

noncomputable def position (b : Board accept) := Equiv.ofBijective _ b.property.1

noncomputable def home (b : Board accept) (x : V) := ((position b).symm x).1

theorem home_mem (b : Board accept) (x : V) : x ∈ b.val (home b x) :=
  List.mem_iff_get.mpr ⟨((position b).symm x).2,(position b).apply_symm_apply x⟩

theorem home_eq (b : Board accept) {i : K} {x : V} (h : x ∈ b.val i) : home b x = i := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  change ((position b).symm (position b ⟨i,j⟩)).1 = i
  exact congrArg (fun p : Spot b.val => p.1) ((position b).symm_apply_apply ⟨i,j⟩)

theorem row_unique (b : Board accept) (i : K) : (b.val i).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro j k e
  have t := b.property.1.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,k⟩) e
  exact Sigma.mk.inj_iff.mp t |>.2 |> eq_of_heq

variable [DecidableEq V] [PartialOrder V] {c : List V}

abbrev Slot (c : List V) := Fin (bound c)

def fits (c : List V) (i : Slot c) (x : V) : Prop :=
  if x ∈ c then i.val = 2 * coreRank c x
  else ∃ j ≤ c.length, i.val = 2*j+1 ∧
    (∀ y ∈ c, y < x → coreRank c y ≤ j) ∧ (∀ y ∈ c, x < y → j < coreRank c y)

def gapBoard (g : Gaps c) : Board (fits c) := by
  refine ⟨fun i => g.blocks i.val,⟨?_,?_⟩,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change (g.blocks i.val).get a = (g.blocks j.val).get b at h
    have e : i = j := Fin.ext ((g.sound i.isLt (List.get_mem _ a)).symm.trans
      (g.sound j.isLt (h.symm ▸ List.get_mem _ b)))
    subst j
    have := List.nodup_iff_injective_get.mp (g.distinct i.val i.isLt) h
    subst b
    rfl
  · intro x
    obtain ⟨i,hi,h⟩ := g.complete x
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
    exact ⟨⟨⟨i,hi⟩,j⟩,hj⟩
  · intro i x hx
    have h := (g.sound i.isLt hx).symm
    by_cases hc : x ∈ c
    · simpa [fits,slot,Core,hc] using h
    · rw [fits,ite_eq_right hc]
      exact ⟨g.gap x,g.bound_gap x hc,by simpa [slot,Core,hc] using h,
        fun _ => g.lower hc,fun _ => g.upper hc⟩

theorem gap_injective (c : List V) : Function.Injective (gapBoard (c := c)) := by
  intro g b e
  have blocks : g.blocks = b.blocks := by
    funext i
    by_cases hi : i < bound c
    · exact congrFun (congrArg Subtype.val e) ⟨i,hi⟩
    · rw [g.outside i (by omega),b.outside i (by omega)]
  refine Gaps.ext_data ?_ blocks
  funext x
  by_cases hx : x ∈ c
  · rw [g.zero_core x hx,b.zero_core x hx]
  have h := (g.outside_slot_iff (g.bound_gap x hx) x).mpr ⟨hx,rfl⟩
  rw [blocks] at h
  exact ((b.outside_slot_iff (g.bound_gap x hx) x).mp h).2.symm

noncomputable def gapOf (b : Board (fits c)) (x : V) :=
  if x ∈ c then 0 else (home b x).val / 2

theorem free_slot (b : Board (fits c)) {x : V} (hx : x ∉ c) :
    gapOf b x ≤ c.length ∧ (home b x).val = 2*gapOf b x+1 ∧
    (∀ y ∈ c, y < x → coreRank c y ≤ gapOf b x) ∧
    (∀ y ∈ c, x < y → gapOf b x < coreRank c y) := by
  have h := b.property.2 _ x (home_mem b x)
  rw [fits,ite_eq_right hx] at h
  obtain ⟨j,hj,e,g⟩ := h
  rw [show gapOf b x = j by rw [gapOf,ite_eq_right hx]; omega]
  exact ⟨hj,e,g⟩

theorem gap_surjective (c : List V) : Function.Surjective (gapBoard (c := c)) := by
  intro b
  let rows := fun i => if h : i < bound c then b.val ⟨i,h⟩ else []
  have key (x) : slot (Core c) (coreRank c) (gapOf b) x = (home b x).val := by
    by_cases h : x ∈ c
    · have e := b.property.2 _ x (home_mem b x)
      simpa [slot,Core,h] using (show (home b x).val = 2*coreRank c x by
        simpa [fits,h] using e).symm
    · simpa [slot,Core,h] using (free_slot b h).2.1.symm
  let g : Gaps c := {
    gap := gapOf b
    blocks := rows
    zero_core := fun x hx => ite_eq_left hx
    bound_gap := fun _ hx => (free_slot b hx).1
    sound := by
      intro i x hi hx
      simp only [rows,dite_eq_left hi] at hx
      rw [key,home_eq b hx]
    distinct := by intro i hi; simp only [rows,dite_eq_left hi]; exact row_unique b _
    complete := by
      intro x
      refine ⟨_,(home b x).isLt,?_⟩
      simp only [rows,dite_eq_left (home b x).isLt]
      exact home_mem b x
    outside := by intro i hi; simp [rows,Nat.not_lt.mpr hi]
    lower := fun {_ y} hx => (free_slot b hx).2.2.1 y
    upper := fun {_ y} hx => (free_slot b hx).2.2.2 y }
  refine ⟨g,Subtype.ext ?_⟩
  funext i
  change rows i.val = b.val i
  simp [rows,i.isLt]

noncomputable def gapEquiv (c : List V) : Gaps c ≃ Board (fits c) :=
  Equiv.ofBijective gapBoard ⟨gap_injective c,gap_surjective c⟩

end HasseCounting
