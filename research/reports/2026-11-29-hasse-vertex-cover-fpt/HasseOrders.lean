import HasseIntervals

/-! Partition all labeled linear extensions by their subsequence
on the chosen cover. The algorithm visits at most h! core orders. -/
namespace HasseCounting
open HasseFixedCoreCount

variable {V : Type} [PartialOrder V]

abbrev Extensions (V : Type) [PartialOrder V] :=
  {l : List V // l.Nodup ∧ (∀ x, x ∈ l) ∧ l.Pairwise (fun a b => ¬ b < a)}

variable [DecidableEq V] [DecidableLT V]

noncomputable def orders (H : Finset V) :=
  H.toList.permutations.toFinset.filter (fun l => l.Pairwise (fun a b => ¬ b < a))

theorem mem_orders (H : Finset V) (c : List V) :
    c ∈ orders H ↔ c.Perm H.toList ∧ c.Pairwise (fun a b => ¬ b < a) := by
  simp [orders]

theorem orders_le (H : Finset V) : (orders H).card ≤ H.card.factorial := by
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_permutations,Finset.length_toList]

theorem core_mem (H : Finset V) (c : ↥(orders H)) (x : V) :
    x ∈ c.val ↔ x ∈ H :=
  ((mem_orders H _).mp c.property).1.mem_iff.trans Finset.mem_toList

def project (H : Finset V) (e : Extensions V) : ↥(orders H) := by
  refine ⟨e.val.filter (fun x => decide (x ∈ H)),(mem_orders _ _).mpr
    ⟨?_,e.property.2.2.filter _⟩⟩
  apply (List.perm_ext_iff_of_nodup (e.property.1.filter _) H.nodup_toList).mpr
  intro x
  simp [e.property.2.1 x]

def fibre (H : Finset V) (c : ↥(orders H)) :
    {e : Extensions V // project H e = c} ≃ FixedExt c.val := by
  have eq (e : Extensions V) :
      project H e = c ↔ e.val.filter (fun x => decide (x ∈ Core c.val)) = c.val := by
    rw [← Subtype.val_inj]
    have h : (fun x => decide (x ∈ Core c.val)) = (fun x => decide (x ∈ H)) := by
      funext x
      exact decide_eq_decide.mpr (core_mem H c x)
    rw [h]
    rfl
  exact {
    toFun := fun ⟨e,h⟩ => ⟨e.val,e.property.1,e.property.2.1,e.property.2.2,(eq e).mp h⟩
    invFun := fun ⟨l,n,m,p,k⟩ => ⟨⟨l,n,m,p⟩,(eq ⟨l,n,m,p⟩).mpr k⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [Fintype V]

instance extensions_finite : Finite (Extensions V) := by
  let a := (Finset.univ : Finset V).toList
  have h (e : Extensions V) : e.val ∈ a.permutations.toFinset := by
    rw [List.mem_toFinset,List.mem_permutations]
    exact (List.perm_ext_iff_of_nodup e.property.1 (Finset.nodup_toList _)).mpr
      (fun x => by simp [e.property.2.1 x])
  exact Finite.of_injective (fun e => (⟨_,h e⟩ : ↥a.permutations.toFinset))
    (fun _ _ k => Subtype.ext (congrArg (fun z : ↥a.permutations.toFinset => z.val) k))

noncomputable def orderedSolve (H : Finset V) : ℚ := ∑ c : ↥(orders H), fixedSolve c.val

theorem ordered_solve (H : Finset V) (hit : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ H ∨ b ∈ H) :
    orderedSolve H = Nat.card (Extensions V) := by
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (project H)).symm,Nat.card_sigma,Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨p,ok⟩ := (mem_orders H _).mp c.property
  rw [Nat.card_congr (fibre H c)]
  refine fixed_solve c.val (p.nodup_iff.mpr H.nodup_toList) ?_ ok
  intro a b h
  rw [core_mem,core_mem]
  exact hit h

end HasseCounting
