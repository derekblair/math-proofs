import MathProofs.C4Input.Counts

/-! A reciprocal adjacency list is a matching of left and right slots.
Slot labels and their grouping into rows stay fixed throughout. -/

noncomputable section
namespace C4Input

open Configuration Finset
open scoped Classical

variable (P : Type) [Membership P P]

abbrev Input := Equiv.Perm (Edge P)
abbrev Slot := Bool × Edge P

variable {P}

/-- True selects a point row, false a line row. The other colour is implicit in the ID. -/
def read (g : Input P) (i : Slot P) : P :=
  if i.1 then ln (g i.2) else pt (g.symm i.2)

def Adj (g : Input P) (x l : P) := ∃ e : Edge P, pt e = x ∧ ln (g e) = l

theorem reciprocal (g : Input P) (x l : P) :
    Adj g x l ↔ ∃ e : Edge P, ln e = l ∧ read g (false,e) = x := by
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact ⟨g e, rfl, by simp [read]⟩
  · rintro ⟨e,rfl,rfl⟩
    exact ⟨g.symm e, rfl, by simp⟩

def Simple (g : Input P) := Function.Injective fun e => (pt e, ln (g e))

def Cycle (g : Input P) :=
  ∃ x y l j : P, x ≠ y ∧ l ≠ j ∧ Adj g x l ∧ Adj g x j ∧ Adj g y l ∧ Adj g y j

def base : Input P := Equiv.refl _
def crossed (s : Switch P) : Input P := Equiv.swap (first s) (second s)

theorem baseSimple : Simple (base (P := P)) := fun _ _ h => Subtype.ext h

theorem baseAdj (x l : P) : Adj base x l ↔ x ∈ l := by
  constructor
  · rintro ⟨e,rfl,rfl⟩
    exact e.property
  · exact fun h => ⟨⟨(x,l), h⟩,rfl,rfl⟩

theorem unchanged (s : Switch P) (e : Edge P) (h : ¬ Hits s e) : crossed s e = e :=
  Equiv.swap_apply_of_ne_of_ne (fun h' => h (.inl h'.symm)) (fun h' => h (.inr h'.symm))

theorem changed (s : Switch P) (i : Slot P) :
    read (crossed s) i ≠ read base i ↔ Hits s i.2 := by
  have hp : pt (first s) ≠ pt (second s) := fun h =>
    s.property.2 (h.symm ▸ (second s).property : pt (first s) ∈ ln (second s))
  have hl : ln (first s) ≠ ln (second s) := fun h =>
    s.property.1 (h.symm ▸ (second s).property : pt (second s) ∈ ln (first s))
  rcases i with ⟨b,e⟩
  constructor
  · contrapose!
    intro h
    have he := unchanged s e h
    cases b <;> simp [read, base, crossed, show Equiv.swap (first s) (second s) e = e from he]
  · rintro (rfl|rfl) <;> cases b <;> simp [read, base, crossed, hp, hl, hp.symm, hl.symm]

theorem fourSlots [Fintype P] (s : Switch P) :
    #{i : Slot P | read (crossed s) i ≠ read base i} = 4 := by
  let pair : Finset (Edge P) := {first s, second s}
  have h : (univ.filter fun i : Slot P => read (crossed s) i ≠ read base i) =
      (univ : Finset Bool) ×ˢ pair := by
    apply Finset.ext
    intro i
    rw [mem_filter, mem_product, changed]
    simp only [Hits, pair, mem_insert, mem_singleton, mem_univ, true_and]
    exact or_congr eq_comm eq_comm
  have ne : first s ≠ second s := s.property.ne
  rw [h, card_product]
  simp [pair, ne]

private theorem incidence (s : Switch P) (e : Edge P) :
    pt e ∈ ln (crossed s e) ↔ ¬ Hits s e := by
  constructor
  · rintro h (h'|h') <;> subst e
    · rw [crossed, Equiv.swap_apply_left] at h
      exact s.property.2 h
    · rw [crossed, Equiv.swap_apply_right] at h
      exact s.property.1 h
  · intro h
    rw [unchanged s e h]
    exact e.property

theorem crossedSimple (s : Switch P) : Simple (crossed s) := by
  intro e f hef
  obtain ⟨hx,hl⟩ := Prod.mk.inj hef
  have h : Hits s e ↔ Hits s f := by
    apply not_iff_not.mp
    rw [← incidence, ← incidence, hx, hl]
  by_cases he : Hits s e
  · have hne : pt (first s) ≠ pt (second s) := fun h' =>
      s.property.2 (h'.symm ▸ (second s).property : pt (first s) ∈ ln (second s))
    have hf := h.mp he
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl
    · rfl
    · exact (hne hx).elim
    · exact (hne hx.symm).elim
    · rfl
  · rw [unchanged s e he, unchanged s f (mt h.mpr he)] at hl
    exact Subtype.ext (Prod.ext hx hl)

variable [ProjectivePlane P P] [Fintype P]

theorem rowSizes (v : P) :
    Fintype.card {e : Edge P // pt e = v} = q P + 1 ∧
    Fintype.card {e : Edge P // ln e = v} = q P + 1 := by
  constructor
  · rw [← degrees P v]
    apply Fintype.card_congr
    exact { toFun := fun e => ⟨ln e.val, by simp only [← e.property]; exact e.val.property⟩
            invFun := fun l => ⟨⟨(v,l.val),l.property⟩,rfl⟩
            left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext e.property.symm rfl))
            right_inv := fun _ => rfl }
  · rw [← dualDegrees P v]
    apply Fintype.card_congr
    exact { toFun := fun e => ⟨pt e.val, by simp only [← e.property]; exact e.val.property⟩
            invFun := fun x => ⟨⟨(x.val,v),x.property⟩,rfl⟩
            left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl e.property.symm))
            right_inv := fun _ => rfl }

theorem slotCount (i : Slot P) :
    #{s : Switch P | read (crossed s) i ≠ read base i} = 2 * q P ^ 3 := by
  simp_rw [changed]
  exact marginal _

omit [Fintype P] in
theorem noCycle : ¬ Cycle (base (P := P)) := by
  rintro ⟨x,y,l,j,hxy,hlj,a,b,c,d⟩
  exact hlj ((Nondegenerate.eq_or_eq ((baseAdj _ _).mp a) ((baseAdj _ _).mp c)
    ((baseAdj _ _).mp b) ((baseAdj _ _).mp d)).resolve_left hxy)

omit [ProjectivePlane P P] [Fintype P] in
private theorem kept (s : Switch P) {x l : P} (h : x ∈ l)
    (ha : x ≠ pt (first s) ∨ l ≠ ln (first s))
    (hb : x ≠ pt (second s) ∨ l ≠ ln (second s)) : Adj (crossed s) x l := by
  let e : Edge P := ⟨(x,l),h⟩
  have he : ¬ Hits s e := by
    rintro (h'|h')
    · exact ha.elim (· (congrArg pt h'.symm)) (· (congrArg ln h'.symm))
    · exact hb.elim (· (congrArg pt h'.symm)) (· (congrArg ln h'.symm))
  exact ⟨e, rfl, by rw [unchanged s e he]⟩

/-- On the new line, discard the second point and the intersection with the old line. -/
theorem yesCycle (s : Switch P) : Cycle (crossed s) := by
  have hl : ln (first s) ≠ ln (second s) := fun h =>
    s.property.1 (h.symm ▸ (second s).property : pt (second s) ∈ ln (first s))
  obtain ⟨z, _, hz⟩ := HasPoints.existsUnique_point P P _ _ hl
  let row : Finset P := {r | r ∈ ln (second s)}
  have hrow : row.card = q P + 1 := by
    rw [← dualDegrees P (ln (second s)), Fintype.card_subtype]
  have hbad : (insert z {pt (second s)} : Finset P).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨r,hr,hr'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert z {pt (second s)} : Finset P).card < row.card by
      have := large P
      omega)
  have hrM := (mem_filter.mp hr).2
  simp only [mem_insert, mem_singleton, not_or] at hr'
  have hrL : r ∉ ln (first s) := fun h => hr'.1 (hz r ⟨h, hrM⟩)
  have hpr : pt (first s) ≠ r := fun h => s.property.2 (h.symm ▸ hrM)
  obtain ⟨j,⟨hpj,hrj⟩,_⟩ := HasLines.existsUnique_line P P _ _ hpr
  have hjL : j ≠ ln (first s) := fun h => hrL (h ▸ hrj)
  have hjM : j ≠ ln (second s) := fun h => s.property.2 (h ▸ hpj)
  exact ⟨_,_,_,_,hpr,hjM,kept s hpj (.inr hjL) (.inr hjM),
    ⟨first s,rfl,by rw [crossed, Equiv.swap_apply_left]⟩,
    kept s hrj (.inr hjL) (.inr hjM), kept s hrM (.inl hpr.symm) (.inl hr'.2)⟩

end C4Input
