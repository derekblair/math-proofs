import MathProofs.C10StrongClique.Profile

/-!
# Two bipartite pieces with incompatible parity

A single template handles all four intermediate constructions. Two edges
of a cycle can change pieces only at a hub. Of the two hubs, only 0
changes color between the two colorings. A closed even cycle would have
to change color convention an even number of times.
-/

namespace C10Profile.TwoHubs

open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000

abbrev V := Fin 19

/-- The smaller color class in each piece has size four. -/
def small : Bool → V → Bool
  | false, u => decide (8 ≤ u.val ∧ u.val < 12)
  | true, u => decide (u = 0 ∨ 16 ≤ u.val)

def part : Bool → V → Prop
  | false, u => u.val < 12
  | true, u => u.val < 2 ∨ 12 ≤ u.val

instance (b u) : Decidable (part b u) := by cases b <;> unfold part <;> infer_instance

def piece (u v : V) : Bool := decide (12 ≤ u.val ∨ 12 ≤ v.val)

def fits (u v : V) : Prop :=
  part (piece u v) u ∧ part (piece u v) v ∧ small (piece u v) u ≠ small (piece u v) v

instance (u v) : Decidable (fits u v) := by unfold fits; infer_instance

private theorem single_defect : ∀ c : Fin 10 → Bool,
    (∀ i j, c i = c (i+1) → c j = c (j+1) → i = j) → ∀ i, c i ≠ c (i+1) :=
  by decide +kernel

private theorem single_change : ∀ c : Fin 10 → Bool,
    (∀ i j, c i ≠ c (i+1) → c j ≠ c (j+1) → i = j) → ∀ i, c i = c 0 :=
  by decide +kernel

private theorem half : ∀ c : Fin 10 → Bool, (∀ i, c i ≠ c (i+1)) →
    (univ.filter fun i => c i = true).card = 5 := by decide +kernel

private theorem change_color : ∀ (a b : Bool) (x : V), part a x → part b x →
    small a x ≠ small b x → x = 0 := by decide +kernel

private theorem change_piece : ∀ (a b : Bool) (x : V), part a x → part b x →
    small a x = small b x → a ≠ b → x = 1 := by decide +kernel

theorem free (G : SimpleGraph V) (ok : ∀ x y, G.Adj x y → fits x y) : Free G := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (cycleGraph_isContained_iff (by decide : 2 < 10)).mpr cyc
  let p (i : Fin 10) := piece (f i) (f (i+1))
  let c (i : Fin 10) := small (p i) (f i)
  have step (i : Fin 10) :
      part (p i) (f i) ∧ part (p i) (f (i+1)) ∧ c i ≠ small (p i) (f (i+1)) :=
    ok _ _ (hf ((show ∀ j : Fin 10, (cycleGraph 10).Adj j (j+1) by decide) i))
  have unique (i j : Fin 10) (e : f (i+1) = f (j+1)) : i = j :=
    add_right_cancel (inj e)
  have defect (i : Fin 10) (e : c i = c (i+1)) : f (i+1) = 0 := by
    apply change_color _ _ _ (step i).2.1 (step (i+1)).1
    exact fun h => (step i).2.2 (e.trans h.symm)
  have alt := single_defect c (fun i j a b => unique i j ((defect i a).trans (defect j b).symm))
  have change (i : Fin 10) (e : p i ≠ p (i+1)) : f (i+1) = 1 := by
    refine change_piece _ _ _ (step i).2.1 (step (i+1)).1 ?_ e
    have a := (step i).2.2
    have b := alt i
    change small (p i) (f (i+1)) = c (i+1)
    cases hc : c i <;> simp [hc] at a b <;> exact a.trans b.symm
  have same := single_change p (fun i j a b => unique i j ((change i a).trans (change j b).symm))
  have bound : ∀ a, (univ.filter fun x => small a x = true).card = 4 := by decide +kernel
  have included : (univ.filter fun i => c i = true).image f ⊆
      (univ.filter fun x => small (p 0) x = true) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by rw [← same i]; exact (mem_filter.mp hi).2⟩
  have h := card_le_card included
  rw [card_image_of_injective _ (show Function.Injective f from inj),half c alt,bound] at h
  omega

/-- Cap d = 5+t. Unused vertices are isolated. -/
def arm (t : Fin 4) (u v : V) : Prop :=
  (u.val < 5+t.val ∧ 8 ≤ v.val ∧ v.val < 12) ∨
  (u = 0 ∧ 12 ≤ v.val ∧ v.val < 13+t.val) ∨
  (u = 1 ∧ 16 ≤ v.val ∧ v.val < 17+t.val)

def bridge (t : Fin 4) (u v : V) : Prop :=
  12 ≤ u.val ∧ u.val < 13+t.val ∧ 16 ≤ v.val ∧ v.val < 17+t.val

instance (t u v) : Decidable (arm t u v) := by unfold arm; infer_instance
instance (t u v) : Decidable (bridge t u v) := by unfold bridge; infer_instance

def H (t : Fin 4) : SimpleGraph V where
  Adj u v := arm t u v ∨ arm t v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨(show ∀ t u, ¬ (arm t u u ∨ arm t u u) by decide +kernel) t⟩

instance (t) : DecidableRel (H t).Adj := fun u v =>
  inferInstanceAs (Decidable (arm t u v ∨ arm t v u))

def G (t : Fin 4) : SimpleGraph V where
  Adj u v := (H t).Adj u v ∨ bridge t u v ∨ bridge t v u
  symm := ⟨fun _ _ h => h.imp (fun a => a.symm) (fun b => b.symm)⟩
  loopless := ⟨(show ∀ t u, ¬ ((H t).Adj u u ∨ bridge t u u ∨ bridge t u u) by decide +kernel) t⟩

instance (t) : DecidableRel (G t).Adj := fun u v =>
  inferInstanceAs (Decidable ((H t).Adj u v ∨ bridge t u v ∨ bridge t v u))

theorem strength : ∀ t, StrongEdges (G t) (H t) := by
  have h : ∀ t a b, (H t).Adj a b → ∀ u v, (H t).Adj u v →
      a = u ∨ a = v ∨ b = u ∨ b = v ∨ (G t).Adj a u ∨ (G t).Adj a v ∨
        (G t).Adj b u ∨ (G t).Adj b v := by decide +kernel
  exact fun t a b u v e f => h t a b e u v f

theorem attains (t : Fin 4) : target (5 + t.val) ∈ sizes (5 + t.val) := by
  have ok : ∀ t x y, (G t).Adj x y → fits x y := by decide +kernel
  have cap : ∀ (t : Fin 4) x, (G t).degree x ≤ 5 + t.val := by decide +kernel
  have card : ∀ t, (H t).edgeFinset.card = target (5 + t.val) := by decide +kernel
  exact ⟨V,inferInstance,G t,H t,inferInstance,inferInstance,fun _ _ h => Or.inl h,
    strength t, free _ (ok t), cap t, card t⟩

end C10Profile.TwoHubs
