import MathProofs.PolyspacePoset.Elimination

/-! The rational order-volume identity, by counting full permutations.
No analytic integration or count oracle is needed. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
  {P H : Finset α} {v : List α} {a b : α} {cs : List (Component α)}

def Independent (cs : List (Component α)) :=
  cs.Pairwise (fun c d => ∀ x ∈ members c, ∀ y ∈ members d, ¬x < y ∧ ¬y < x)

omit [DecidableLT α] [DecidableEq α] in
theorem in_same_unit (ind : Independent cs) (ma : a ∈ cs.flatMap members)
    (mb : b ∈ cs.flatMap members) (lt : a < b) : ∃ c ∈ cs, a ∈ members c ∧ b ∈ members c := by
  induction cs with
  | nil => simp at ma
  | cons c cs ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp ind
    rw [List.flatMap_cons,List.mem_append] at ma mb
    rcases ma with ma|ma <;> rcases mb with mb|mb
    · exact ⟨c,List.mem_cons_self ..,ma,mb⟩
    · obtain ⟨d,h,k⟩ := List.mem_flatMap.mp mb
      exact False.elim ((sep d h _ ma _ k).1 lt)
    · obtain ⟨d,h,k⟩ := List.mem_flatMap.mp ma
      exact False.elim ((sep d h _ mb _ k).2 lt)
    · obtain ⟨d,h,k⟩ := ih tail ma mb
      exact ⟨d,List.mem_cons_of_mem _ h,k⟩

theorem within_unit {c : Component α} (ok : SoundUnit c) (pass : acceptsUnit v H c)
    (ma : a ∈ members c) (mb : b ∈ members c) (lt : a < b) : v.idxOf a < v.idxOf b := by
  cases c with
  | single x => simp [members] at ma mb; exact False.elim (lt.ne (ma.trans mb.symm))
  | pair x y =>
    have k : x < y := ok
    have e := pass.2.2
    simp [members] at ma mb
    rcases ma with rfl|rfl <;> rcases mb with rfl|rfl <;> first
      | exact e
      | exact False.elim (lt_irrefl _ lt)
      | exact False.elim (lt.not_ge k.le)

theorem valid_word (hv : v ∈ arrangements P) (cover : H ∪ (cs.flatMap members).toFinset = P)
    (ok : ∀ c ∈ cs, SoundUnit c) (ind : Independent cs) :
    (respects v H ∧ ∀ c ∈ cs, acceptsUnit v H c) ↔ respects v P := by
  have sub : H ⊆ P := cover ▸ subset_union_left
  have ms (x : α) (m : x ∈ cs.flatMap members) : x ∈ P :=
    cover ▸ mem_union_right _ (List.mem_toFinset.mpr m)
  constructor
  · rintro ⟨core,pass⟩
    have individual (x) (m : x ∈ cs.flatMap members) : between v H x x := by
      obtain ⟨c,h,hx⟩ := List.mem_flatMap.mp m
      have k := pass c h
      cases c with
      | single y => obtain rfl := List.mem_singleton.mp hx; exact k
      | pair y z =>
        simp [members] at hx
        rcases hx with rfl|rfl
        · exact k.1
        · exact k.2.1
    intro x hx y hy lt
    have mx := List.mem_toFinset.mp ((mem_arrangements.mp hv).2.symm ▸ hx)
    rw [← cover,mem_union,List.mem_toFinset] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact core x hx y hy lt
    · have k := (individual y hy).2
      apply lt_of_le_of_ne (le_of_not_gt (fun e => k ⟨x,mem_filter.mpr ⟨hx,lt⟩,e⟩))
      exact mt (List.idxOf_inj mx).mp lt.ne
    · exact (individual x hx).1 y (mem_filter.mpr ⟨hy,lt⟩)
    · obtain ⟨c,h,u,w⟩ := in_same_unit ind hx hy lt
      exact within_unit (ok c h) (pass c h) u w lt
  · intro good
    have band' (x : α) (m : x ∈ P) : between v H x x := by
      refine ⟨fun y h => good x m y (sub (mem_filter.mp h).1) (mem_filter.mp h).2,?_⟩
      rintro ⟨y,h,e⟩
      exact e.not_ge (good y (sub (mem_filter.mp h).1) x m (mem_filter.mp h).2).le
    refine ⟨fun x hx y hy => good x (sub hx) y (sub hy),?_⟩
    intro c h
    have label (x) (m : x ∈ members c) := ms x (List.mem_flatMap.mpr ⟨c,h,m⟩)
    cases c with
    | single x => exact band' _ (label x (by simp [members]))
    | pair x y =>
      have l := label x (by simp [members])
      have r := label y (by simp [members])
      exact ⟨band' _ l,band' _ r,good _ l _ r (ok _ h)⟩

theorem volume_identity (hn : (cs.flatMap members).Nodup)
    (d : Disjoint H (cs.flatMap members).toFinset)
    (cover : H ∪ (cs.flatMap members).toFinset = P) (ok : ∀ c ∈ cs, SoundUnit c)
    (ind : Independent cs) :
    (P.card.factorial:ℚ) * pathSum (families H (generate H cs initial)) =
      2^cs.length * ((extensions P).card:ℚ) := by
  have sub : (cs.flatMap members).toFinset ⊆ P := cover ▸ subset_union_right
  rw [volume_expansion hn d cover.le,eliminate cs ok hn sub d _
    (fun _ h => flag_no h) (core_fixed d),← respects_count]
  congr 1
  exact sum_congr rfl fun v hv => by rw [← flag_and,valid_word hv cover ok ind]

end PolyspacePoset.Volume
