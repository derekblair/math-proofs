import MathProofs.PolyspacePoset.AntMass

/-! Antichain bounds with one distinguished vertex deleted. The latter
bound is uniform in the vertex, so the next link can hit either unit. -/
namespace PolyspacePoset.Volume
open Finset

variable {α : Type} [DecidableEq α]

theorem block_split {xs ys : List α} (h : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ Disjoint xs.toFinset ys.toFinset := by
  obtain ⟨a,b,c⟩ := List.nodup_append.mp h
  exact ⟨a,b,disjoint_left.mpr fun _ x y => c _ (List.mem_toFinset.mp x) _ (List.mem_toFinset.mp y) rfl⟩

abbrev Group (α : Type) := Component (Component α)

def vertices (c : Group α) := (members c).flatMap members

def dualLink : Group α → Bool
  | .single _ => false
  | .pair a b => isPair a && isPair b

def exceptional : Group α → Bool
  | .single _ => false
  | .pair a b => !(isPair a && isPair b)

def unitPrice (u : Component α) : ℚ := if isPair u then 3/2 else 5/4
def missing (u : Component α) : ℚ := if isPair u then 5/4 else 1

def priceGroup : Group α → ℚ
  | .single u => unitPrice u
  | .pair a b => unitPrice a * unitPrice b * if isPair a && isPair b then 35/36 else 29/30

def missed (c : Group α) := priceGroup c * if exceptional c then (25/29 : ℚ) else 6/7

variable [PartialOrder α] [DecidableLT α] {X Y : Finset α} {u v p q : ℚ}

structure Charge (X : Finset α) (u p : ℚ) : Prop where
  total : zeta X ≤ u
  erase : ∀ x ∈ X, zeta (X.erase x) ≤ p
  le : p ≤ u

theorem Charge.relax (h : Charge X u p) (hu : u ≤ v) (hp : p ≤ q) (hq : q ≤ v) :
    Charge X v q :=
  ⟨h.total.trans hu,fun x hx => (h.erase x hx).trans hp,hq⟩

theorem Charge.connect (h : Charge X u p) (k : Charge Y v q) (hd : Disjoint X Y)
    (e : ∃ a ∈ X, ∃ b ∈ Y, a < b ∨ b < a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Charge (X ∪ Y) (u*v-(u-p)*(v-q)) (max (p*v) (u*q)) := by
  obtain ⟨a,ha,b,hb,link⟩ := e
  refine ⟨zeta_link hd link h.total k.total (h.erase a ha) (k.erase b hb) h.le k.le,?_,?_⟩
  · intro x hx
    rw [erase_union_distrib]
    rcases mem_union.mp hx with hx|hy
    · rw [erase_eq_of_notMem (disjoint_left.mp hd hx)]
      exact (zeta_mul (hd.mono_left (erase_subset x X))).trans
        ((mul_le_mul (h.erase _ hx) k.total (zeta_nn _) hp).trans (le_max_left ..))
    · rw [erase_eq_of_notMem (disjoint_right.mp hd hy)]
      exact (zeta_mul (hd.mono_right (erase_subset x Y))).trans
        ((mul_le_mul h.total (k.erase _ hy) (zeta_nn _) (hp.trans h.le)).trans (le_max_right ..))
  · exact max_le (by nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hq])
      (by nlinarith [mul_nonneg hp (sub_nonneg.mpr k.le)])

theorem charge_one (x : α) : Charge {x} (5/4) 1 := by
  refine ⟨(unrestricted_ant _).trans (by simp),?_,by norm_num⟩
  intro y hy
  obtain rfl := mem_singleton.mp hy
  exact (unrestricted_ant _).trans (by simp)

def SoundUnit : Component α → Prop
  | .single _ => True
  | .pair a b => a < b

theorem charge_unit (c : Component α) (h : SoundUnit c) :
    Charge (members c).toFinset (unitPrice c) (missing c) := by
  cases c with
  | single x => simpa [members,unitPrice,missing,isPair] using charge_one x
  | pair x y =>
    have lt : x < y := h
    have k := (charge_one x).connect (charge_one y) (by simp [lt.ne])
      ⟨x,by simp,y,by simp,.inl lt⟩ (by norm_num) (by norm_num)
    simp only [members,List.toFinset_cons,List.toFinset_nil]
    rw [← singleton_union]
    exact k.relax (by norm_num [unitPrice,isPair]) (by norm_num [missing,isPair])
      (by norm_num [unitPrice,missing,isPair])

omit [DecidableEq α] in
theorem cross_witness {a b : Component α} (h : cross comparable a b = true) :
    ∃ x ∈ members a, ∃ y ∈ members b, x < y ∨ y < x := by
  simpa [cross,comparable,List.any_eq_true] using h

def SoundGroup (g : Group α) := grouped (cross comparable) g ∧ ∀ u ∈ members g, SoundUnit u

set_option maxHeartbeats 600000 in
theorem charge_group (g : Group α) (h : SoundGroup g) (hn : (vertices g).Nodup) :
    Charge (vertices g).toFinset (priceGroup g) (missed g) := by
  cases g with
  | single a =>
    simp only [vertices,members,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply (charge_unit a (h.2 a (by simp [members]))).relax le_rfl
    all_goals cases a <;> norm_num [missed,exceptional,priceGroup,unitPrice,missing,isPair]
  | pair a b =>
    have e : vertices (.pair a b) = members a ++ members b := by simp [vertices,members]
    rw [e] at hn
    rw [e,List.toFinset_append]
    obtain ⟨x,hx,y,hy,lt⟩ := cross_witness h.1
    have l := charge_unit a (h.2 _ (by simp [members]))
    have r := charge_unit b (h.2 _ (by simp [members]))
    apply (l.connect r (block_split hn).2.2
      ⟨x,List.mem_toFinset.mpr hx,y,List.mem_toFinset.mpr hy,lt⟩
      (by unfold missing; split <;> norm_num) (by unfold missing; split <;> norm_num)).relax
    all_goals cases a <;> cases b <;>
      norm_num [missed,exceptional,priceGroup,unitPrice,missing,isPair,max_def]

end PolyspacePoset.Volume
