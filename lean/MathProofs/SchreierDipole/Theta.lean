import Mathlib.Tactic.Push
import MathProofs.SchreierDipole.Arms
import Mathlib.GroupTheory.Coset.Card

namespace SchreierDipole

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

def gain (c : Fin 3) (a : Coset H) : Coset H :=
  if c = 0 then a else if c = 1 then move H x a else move H y a

theorem routes (u v : Vertex (Coset H)) (h : Edge H x y u v) :
    ∃ i, Arms.Matches (gain H x y) u v i := by
  have run (a b : Coset H) (e : Edge H x y (false,a) (true,b)) :
      ∃ c, gain H x y c a = b := by
    rcases e with he | he | he
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
  rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩
  · exact False.elim h
  · obtain ⟨c,rfl⟩ := run a b h
    exact ⟨(c,a), Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨c,rfl⟩ := run b a h
    exact ⟨(c,b), Or.inr ⟨rfl,rfl⟩⟩
  · exact False.elim h

theorem compress {W : Type*} {D : W → W → Prop} (sym : ∀ u v, D u v → D v u)
    {k : ℕ} (pos : 0 < k) (p : Arms (gain H x y) D (2^k))
    (solve : Proper H x y → Dyadic (Edge H x y)) : Dyadic D := by
  by_cases hp : Proper H x y
  · exact (p.subdivision sym (routes H x y)).dyadic (solve hp)
  unfold Proper at hp
  push Not at hp
  obtain ⟨a,h⟩ := hp
  by_cases e : a = move H x a
  · exact Arms.pair sym p pos (c := 0) (d := 1) (a := a) (by decide) e
  by_cases e' : a = move H y a
  · exact Arms.pair sym p pos (c := 0) (d := 2) (a := a) (by decide) e'
  exact Arms.pair sym p pos (c := 1) (d := 2) (a := a) (by decide) (h e e')

/-- The smaller two-mark action is on a subgroup orbit. A witness gives
actual paths and their disjointness, with no cycle premise. -/
def Contractible : Prop :=
  ∃ (K : Subgroup G) (a b : K) (k : ℕ), 0 < k ∧
    Subgroup.closure ({a,b} : Set K) = ⊤ ∧
    Nat.card (Coset (H.comap K.subtype)) < Nat.card (Coset H) ∧
    Nonempty (Arms (gain (H.comap K.subtype) a b) (Edge H x y) (2^k))

variable (K : Subgroup G)

theorem subgroup_derived : (commutator K).map K.subtype ≤ commutator G := by
  rw [K.map_subtype_commutator, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

theorem subgroup_meta [IsMulCommutative (commutator G)] : IsMulCommutative (commutator K) := by
  have h : commutator K ≤ (commutator G).subgroupOf K :=
    Subgroup.map_le_iff_le_comap.mp (subgroup_derived K)
  exact .of_setLike_mul_comm fun _ ha _ hb => setLike_mul_comm (h ha) (h hb)

theorem subgroup_odd (odd : ¬2 ∣ Nat.card (commutator G)) :
    ¬2 ∣ Nat.card (commutator K) := by
  let f : commutator K →* commutator G :=
    (K.subtype.comp (commutator K).subtype).codRestrict (commutator G)
      (fun a => subgroup_derived K ⟨a,a.property,rfl⟩)
  have inj : Function.Injective f := by
    intro a b h
    have he : (a.val : G) = (b.val : G) := congrArg (fun z : commutator G => (z : G)) h
    exact Subtype.ext (Subtype.ext he)
  exact fun h => odd (dvd_trans h (Subgroup.card_dvd_of_injective f inj))

end SchreierDipole
