import MathProofs.DyadicRank.MomentJoint

/-! If a middle equals the shared vertex, another middle links
the two endpoints away from it. This is where two paths and
injectivity of the middle roles are needed. -/
namespace DyadicRank.MomentJoint
open Route (Input)
variable {n p : ℕ} {N : Input n} {u x y : Fin n} {f : Fin n → Bool} {g : Fin p → Fin n}

theorem avoids (hp : 2 ≤ p) (hg : Function.Injective g) (u : Fin n) :
    ∃ j, g j ≠ u := by
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin p := ⟨1,hp⟩
  by_cases h : g i = u
  · refine ⟨j,fun e => ?_⟩
    have he : (1 : ℕ) = 0 := congrArg Fin.val (hg (e.trans h.symm))
    omega
  · exact ⟨i,h⟩

def Valid (N : Input n) (x y : Fin n) (g : Fin p → Fin n) : Prop :=
  Function.Injective g ∧ ∀ j, g j ≠ x ∧ g j ≠ y ∧ g j ∈ N x ∧ y ∈ N (g j)

theorem colours (hc : Closed N u f) (hp : 2 ≤ p) (hxy : x ≠ y)
    (hv : Valid N x y g) (j : Fin p) :
    edge u f x (g j) = edge u f x y ∧ edge u f (g j) y = edge u f x y := by
  obtain ⟨hxj,hyj,hl,hr⟩ := hv.2 j
  by_cases hx : x = u
  · have hj : g j ≠ u := fun he => hxj (he.trans hx.symm)
    have hy : y ≠ u := fun he => hxy (hx.trans he.symm)
    have he := hc _ _ hr hj hy
    simp only [edge,ite_eq_left hx,ite_eq_right hj]
    exact ⟨he,he⟩
  · refine ⟨by simp only [edge,ite_eq_right hx],?_⟩
    by_cases hj : g j = u
    · have hy : y ≠ u := fun he => hyj (hj.trans he.symm)
      obtain ⟨k,hk⟩ := avoids hp hv.1 u
      obtain ⟨_,_,ha,hb⟩ := hv.2 k
      rw [edge,edge,ite_eq_left hj,ite_eq_right hx]
      exact ((hc _ _ ha hx hk).trans (hc _ _ hb hk hy)).symm
    · rw [edge,edge,ite_eq_right hj,ite_eq_right hx]
      exact (hc _ _ hl hx hj).symm

theorem valid_iff (hc : Closed N u f) (hp : 2 ≤ p) (hxy : x ≠ y) (b : Bool) :
    Valid (part N u f b) x y g ↔ Valid N x y g ∧ edge u f x y = b := by
  constructor
  · intro h
    have hv : Valid N x y g := by
      refine ⟨h.1,fun j => ?_⟩
      obtain ⟨ha,hb,hl,hr⟩ := h.2 j
      exact ⟨ha,hb,((mem_part _ _ _ _ _ _).mp hl).1,((mem_part _ _ _ _ _ _).mp hr).1⟩
    let i : Fin p := ⟨0,by omega⟩
    have he := ((mem_part _ _ _ _ _ _).mp (h.2 i).2.2.1).2
    exact ⟨hv,(colours hc hp hxy hv i).1.symm.trans he⟩
  · rintro ⟨hv,he⟩
    refine ⟨hv.1,fun j => ?_⟩
    obtain ⟨ha,hb,hl,hr⟩ := hv.2 j
    obtain ⟨hl',hr'⟩ := colours hc hp hxy hv j
    exact ⟨ha,hb,(mem_part _ _ _ _ _ _).mpr ⟨hl,hl'.trans he⟩,
      (mem_part _ _ _ _ _ _).mpr ⟨hr,hr'.trans he⟩⟩

end DyadicRank.MomentJoint
