import MathProofs.SchreierDipole.Roster
import MathProofs.SchreierDipole.Wide

/-! Use two choices of the identity matching. The only simultaneous
radius-four obstruction has an arm contraction. -/
namespace SchreierDipole
namespace Radius

open Flat
variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

theorem move_back (a : Coset H) : move H x⁻¹ (move H x a) = a := by
  refine Quotient.inductionOn a ?_
  intro g
  change coset H (g * x * x⁻¹) = coset H g
  rw [mul_inv_cancel_right]

def rename (v : Vertex (Coset H)) : Vertex (Coset H) :=
  (v.1, if v.1 then move H x v.2 else v.2)

theorem transfer (h : Dyadic (Edge H x⁻¹ (y * x⁻¹))) : Dyadic (Edge H x y) := by
  have inj : Function.Injective (rename H x) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain ⟨rfl,he⟩ := Prod.mk.inj e
    refine Prod.ext rfl ?_
    cases i
    · exact he
    · exact (move_back H x a).symm.trans
        ((congrArg (move H x⁻¹) he).trans (move_back H x b))
  have step (a b : Coset H) : Edge H x⁻¹ (y * x⁻¹) (false,a) (true,b) →
      Edge H x y (false,a) (true,move H x b) := by
    rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simpa using (move_back H x⁻¹ a).symm)
    · right
      right
      refine Quotient.inductionOn a ?_
      intro g
      change coset H (g*y) = coset H (g*(y*x⁻¹)*x)
      rw [← mul_assoc, inv_mul_cancel_right]
  apply h.map _ inj
  rintro ⟨_ | _,a⟩ ⟨_ | _,b⟩
  · exact id
  · exact step a b
  · exact step b a
  · exact id

def swap (d : Site) : Site := (-(d.1 + d.2),d.2)

theorem transport (d : Site) :
    marked x⁻¹ (y*x⁻¹) d = marked x y (swap d) := by
  simp only [swap, marked, map_mul, map_inv, mul_zpow, inv_zpow, zpow_neg, zpow_add]
  simp only [mul_inv_rev]
  ac_rfl

theorem blocked (L : AddSubgroup Site) (small : free L 3)
    (bad : ¬∀ d : Site, Near d → d ∈ L → d = 0) :
    ((3,1) : Site) ∈ L ∨ ((2,2) : Site) ∈ L := by
  push Not at bad
  obtain ⟨d, near, mem, ne⟩ := bad
  rcases near with h | rfl | rfl | rfl | rfl
  · exact False.elim (ne (small _ mem (by simpa only [radius, max_le_iff, and_assoc] using h)))
  · exact Or.inl mem
  · exact Or.inl (L.neg_mem mem)
  · exact Or.inr mem
  · exact Or.inr (L.neg_mem mem)

theorem joint (L : AddSubgroup Site) (small : free L 3)
    (first : ((3,1) : Site) ∈ L ∨ ((2,2) : Site) ∈ L)
    (second : ((-4,1) : Site) ∈ L ∨ ((-4,2) : Site) ∈ L) :
    ((2,2) : Site) ∈ L ∧ ((6,0) : Site) ∈ L := by
  have impossible {u v : Site} (a : u ∈ L) (b : v ∈ L)
      (short : radius (u + v) ≤ 3) (ne : u + v ≠ 0) : False :=
    ne (small _ (L.add_mem a b) short)
  rcases first with a | a <;> rcases second with b | b
  · exact False.elim (impossible a b (by decide) (by decide))
  · exact False.elim (impossible a b (by decide) (by decide))
  · exact False.elim (impossible a b (by decide) (by decide))
  · exact ⟨a, L.sub_mem a b⟩

def twelve : Projected.Pattern := ⟨6,2,2,2,[0,1,0,1],[1,2,1,2],[2,0,2,0]⟩

theorem classify (L : AddSubgroup Site) (small : free L 3)
    (one : ((2,2) : Site) ∈ L) (two : ((6,0) : Site) ∈ L) (p q : Site) :
    q - p ∈ L ↔ twelve.code p = twelve.code q := by
  let i := q.1 - p.1
  let j := q.2 - p.2
  let b := j / 2
  let a := (i - 2*b + 3) / 6
  let v : Site := (i - 2*b - 6*a, j - 2*b)
  have e : q - p = v + (b • ((2,2) : Site) + a • ((6,0) : Site)) := by
    ext <;> simp [v, i, j] <;> omega
  rw [e, L.add_mem_cancel_right (L.add_mem (L.zsmul_mem one b) (L.zsmul_mem two a))]
  have hr : radius v ≤ 3 := by
    simp only [radius, v, max_le_iff, a, b]
    omega
  have eq : v = 0 ↔ twelve.code p = twelve.code q := by
    change v = ((0, 0) : Site) ↔ _
    simp only [v, Prod.mk.injEq, a, b, i, j,
      Projected.Pattern.code, twelve]
    omega
  exact ⟨fun h => eq.mp (small _ h hr), fun h => (eq.mpr h).symm ▸ L.zero_mem⟩

theorem from_roster [Finite (Coset H)] {r : Projected.Pattern} (hr : r ∈ Projected.roster)
    (codes : ∀ p q, q - p ∈ periods H x y ↔ r.code p = r.code q) :
    Contractible H x y := by
  let B := (stabilizerImage H).comap Abelianization.of
  have sub : H ≤ B := fun g hg => ⟨g,hg,rfl⟩
  have ab : commutator G ≤ B := by
    intro g hg
    change Abelianization.of g ∈ stabilizerImage H
    rw [of_derived ⟨g,hg⟩]
    exact Subgroup.one_mem _
  have same : stabilizerImage B = stabilizerImage H := by
    refine le_antisymm ?_ (Subgroup.map_mono sub)
    rintro _ ⟨g,hg,rfl⟩
    exact hg
  apply Projected.roster_contracts H B x y sub ab
  refine ⟨r, hr, ?_⟩
  intro p q
  rw [point_eq B x y ab, ← codes]
  change marked x y (q - p) ∈ stabilizerImage B ↔ marked x y (q - p) ∈ stabilizerImage H
  rw [same]

theorem contraction [Finite (Coset H)] (small : free (periods H x y) 3)
    (one : ((2,2) : Site) ∈ periods H x y) (two : ((6,0) : Site) ∈ periods H x y) :
    Contractible H x y := by
  have member : twelve ∈ Projected.roster := by
    unfold Projected.roster
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact from_roster H x y member (classify _ small one two)

theorem dichotomy [Finite (Coset H)] [IsMulCommutative (commutator G)]
    (small : free (periods H x y) 3) : Dyadic (Edge H x y) ∨ Contractible H x y := by
  by_cases h : Clear H x y
  · exact Or.inl (clear_short H x y h).dyadic
  by_cases h' : Clear H x⁻¹ (y*x⁻¹)
  · exact Or.inl (transfer H x y (clear_short _ _ _ h').dyadic)
  have co : free (periods H x⁻¹ (y*x⁻¹)) 3 := by
    intro d hd hr
    change marked x⁻¹ (y*x⁻¹) d ∈ stabilizerImage H at hd
    rw [transport] at hd
    have hs : radius (swap d) ≤ 3 := by
      simp only [radius, swap, max_le_iff] at *
      omega
    have he := small (swap d) hd hs
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
    all_goals
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      simp only [swap, Prod.fst_zero, Prod.snd_zero] at ha hb
      omega
  have mem {d} (hd : d ∈ periods H x⁻¹ (y*x⁻¹)) : swap d ∈ periods H x y := by
    change marked x y (swap d) ∈ stabilizerImage H
    rw [← transport]
    exact hd
  have b := (blocked _ co h').imp (fun e => mem e) (fun e => mem e)
  obtain ⟨one,two⟩ := joint _ small (blocked _ small h) b
  exact Or.inr (contraction H x y small one two)

end Radius
end SchreierDipole
