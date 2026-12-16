import MathProofs.PolyspacePoset.Groups

/-! The exceptional adjustment is paid once per mixed first link.
It suffices even if a second link joins two exceptional groups. -/

namespace PolyspacePoset.Volume
open Finset
variable {α : Type}

def extra : ℚ := 825/841 * (49/48)
def toll (g : Group α) := priceGroup g * if exceptional g then extra else 1

theorem group_nn (g : Group α) : 0 ≤ priceGroup g := by
  cases g <;> simp only [priceGroup,unitPrice] <;> split_ifs <;> norm_num

theorem toll_ge (g : Group α) : priceGroup g ≤ toll g := by
  apply le_mul_of_one_le_right (group_nn g)
  split <;> norm_num [extra]

theorem toll_nn (g : Group α) : 0 ≤ toll g := (group_nn g).trans (toll_ge g)

theorem second_saving (a b : Group α) :
    priceGroup a * priceGroup b - (priceGroup a - missed a) * (priceGroup b - missed b)
    ≤ toll a * toll b * (48/49) := by
  unfold missed toll
  have h := mul_nonneg (group_nn a) (group_nn b)
  cases ha : exceptional a <;> cases hb : exceptional b <;>
    norm_num [extra] <;> linarith

variable [DecidableEq α] [PartialOrder α] [DecidableLT α]

omit [DecidableEq α] in
theorem witnessed {a b : Group α} (h : cross (cross comparable) a b = true) :
    ∃ x ∈ vertices a, ∃ y ∈ vertices b, x < y ∨ y < x := by
  obtain ⟨u,hu,e⟩ := List.any_eq_true.mp h
  obtain ⟨v,hv,k⟩ := List.any_eq_true.mp e
  obtain ⟨x,hx,y,hy,lt⟩ := cross_witness k
  exact ⟨x,List.mem_flatMap.mpr ⟨u,hu,hx⟩,y,List.mem_flatMap.mpr ⟨v,hv,hy⟩,lt⟩

theorem paired_charge {a b : Group α} (ha : SoundGroup a) (hb : SoundGroup b)
    (h : cross (cross comparable) a b = true) (hn : (vertices a ++ vertices b).Nodup) :
    zeta (vertices a ++ vertices b).toFinset ≤ toll a * toll b * (48/49) := by
  obtain ⟨l,r,d⟩ := block_split hn
  obtain ⟨x,hx,y,hy,lt⟩ := witnessed h
  have A := charge_group _ ha l
  have B := charge_group _ hb r
  rw [List.toFinset_append]
  exact (zeta_link d lt A.total B.total (A.erase _ (List.mem_toFinset.mpr hx))
    (B.erase _ (List.mem_toFinset.mpr hy)) A.le B.le).trans (second_saving a b)

theorem second_charge (gs : List (Component (Group α)))
    (valid : ∀ g ∈ gs.flatMap members, SoundGroup g)
    (links : ∀ c ∈ gs, grouped (cross (cross comparable)) c)
    (hn : ((gs.flatMap members).flatMap vertices).Nodup) :
    zeta ((gs.flatMap members).flatMap vertices).toFinset ≤
      ((gs.flatMap members).map toll).prod * (48/49)^pairs gs := by
  induction gs with
  | nil => simpa [pairs,zeta] using unrestricted_ant (∅ : Finset α)
  | cons c gs ih =>
    rw [List.flatMap_cons] at valid hn ⊢
    rw [List.flatMap_append] at hn ⊢
    obtain ⟨h,k,d⟩ := block_split hn
    have tail := ih (fun g hg => valid _ (List.mem_append_right _ hg))
      (fun e he => links e (List.mem_cons_of_mem _ he)) k
    have head (a) (ha : a ∈ members c) := valid a (List.mem_append_left _ ha)
    have l : zeta ((members c).flatMap vertices).toFinset ≤
        ((members c).map toll).prod * (48/49)^pairs [c] := by
      have e := links c (List.mem_cons_self ..)
      cases c with
      | single a =>
        simp only [members,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
        simpa [members,pairs] using
          (charge_group a (head _ (by simp [members])) h).total.trans (toll_ge a)
      | pair a b =>
        simp only [members,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
        simpa [members,pairs] using paired_charge
          (head a (by simp [members])) (head b (by simp [members])) e h
    rw [List.toFinset_append,List.map_append,List.prod_append,
      show pairs (c::gs) = pairs [c]+pairs gs by cases c <;> simp [pairs,Nat.add_comm],pow_add]
    apply (zeta_mul d).trans
    exact (mul_le_mul l tail (zeta_nn _) ((zeta_nn _).trans l)).trans (le_of_eq (by ring))

end PolyspacePoset.Volume
