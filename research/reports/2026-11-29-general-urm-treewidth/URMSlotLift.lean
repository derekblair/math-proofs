import URMTraceNames

namespace URMForestLift.Reduction

variable {I U V W : Type} [LinearOrder W]

/-- Change orientation or include isolated vertices without changing decisions. -/
def reframe {p : I → U × U} {q : I → V × V} (w : I → W)
    {f : U → V} (inj : Function.Injective f)
    (h : ∀ i, Same ((p i).map f f) (q i)) : Lift p w q w where
  vertex := f
  up := id
  down := id
  recover _ := rfl
  loss _ _ := Iff.rfl
  greedy s a := by
    have test (r : I → Prop) := mappedTest (f := id) (q := q) h inj
      (s := r) (r := r) (by simp)
    exact ⟨fun i hi b => a.bridge i hi ((test _ i).mpr b),
      fun i => (test _ i).mp (a.span i)⟩
  reach s t x y := by
    let r := fun e => s e ∧ t ≤ w e
    have : Nonempty U := ⟨x⟩
    let b := Function.invFun f
    have hb : Function.LeftInverse b f := Function.leftInverse_invFun inj
    have back (i : I) : Same ((q i).map b b) (p i) := by
      rcases h i with e|e
      · rw [← e]; left; exact Prod.ext (hb _) (hb _)
      · rw [show q i = ((p i).map f f).swap by rw [e]; rfl]
        right; exact Prod.ext (hb _) (hb _)
    constructor
    · intro a
      simpa only [hb _] using transport b
        (fun i hi => mappedEdge (f := id) (q := p) (r := r) back i hi) a
    · exact transport f (fun i hi => mappedEdge (f := id) (q := q) h i hi)

variable [LinearOrder V]

/-- Orient the contracted pair as prescribed by the uncontracted incidence. -/
theorem align {x y : V} (d : x ≠ y) (f : U → V) (z : U × U) (a : V × V)
    (h : Same (z.map f f) (a.map (squash x y) (squash x y))) :
    ∃ u, Same z u ∧ u.map f f = (old d a).map Subtype.val Subtype.val := by
  rcases h with h|h <;> rcases old_same d a with k|k
  · exact ⟨z,.inl rfl,h.trans k.symm⟩
  · exact ⟨z.swap,.inr rfl,by rw [k,← h]; rfl⟩
  · exact ⟨z.swap,.inr rfl,by rw [k]; exact congrArg Prod.swap h⟩
  · exact ⟨z,.inl rfl,h.trans k.symm⟩

def pop (x : V) (f : U → V) (z : Option U) := z.elim x f

theorem restoreSlots {x y : V} (d : x ≠ y) (f : U → V) (hy : ∃ u, f u = y)
    (p : I → U × U) (a : I → V × V) (w : I → W) (b : W)
    (h : ∀ j, Same ((p j).map f f) ((a j).map (squash x y) (squash x y)))
    (ok : ∀ j, (a j).1 = x ∨ (a j).2 = x →
      (a j).1 ≠ (a j).2 ∧ w j ≤ b ∧
      ∀ k, (a k).1 = x ∨ (a k).2 = x → k = j) :
    ∃ q : Option I → Option U × Option U, ∃ L : Lift p w q (score w b),
      L.vertex = some ∧ L.up = extend ∧ L.down = (fun r i => r (some i)) ∧
      (q none).map (pop x f) (pop x f) = (x,y) ∧
      ∀ j, Same ((q (some j)).map (pop x f) (pop x f)) (a j) := by
  classical
  choose u hu eq using fun j => align d f (p j) (a j) (h j)
  let A := reframe (p := p) (q := u) w Function.injective_id hu
  have off (k) (hk : ¬ ((a k).1 = x ∨ (a k).2 = x)) :
      Same ((u k).map f f) (a k) := by
    rw [eq]
    exact untouched d _ hk
  by_cases hit : ∃ j, (a j).1 = x ∨ (a j).2 = x
  · obtain ⟨j,hj⟩ := hit
    obtain ⟨ne,le,one⟩ := ok j hj
    obtain ⟨c,e⟩ := cut d _ ne hj
    refine ⟨_,A.thenLift (subdivision u w j b le),rfl,rfl,rfl,?_,?_⟩
    · exact Prod.ext rfl ((congrArg Prod.snd (eq j)).trans e)
    intro k
    by_cases same : k = j
    · subst k
      simp only [splitEdge,ite_true]
      change Same (f (u j).1,x) _
      rw [show f (u j).1 = (old d (a j)).1.val from congrArg Prod.fst (eq j)]
      exact c
    · simp only [splitEdge,same,ite_false]
      exact off k (fun hk => same (one k hk))
  · obtain ⟨v,hv⟩ := hy
    exact ⟨_,A.thenLift (pendant u w v b),rfl,rfl,rfl,Prod.ext rfl hv,
      fun k => off k (fun hk => hit ⟨k,hk⟩)⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.reframe
#print axioms URMForestLift.Reduction.align
#print axioms URMForestLift.Reduction.restoreSlots

namespace URMForestLift.Reduction

variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

abbrev removed (F : Type) (l : List (V × Option E)) : List (E ⊕ F) :=
  (l.filterMap Prod.snd).map Sum.inl

/-- The input may use either orientation for each final occurrence. -/
theorem Trace.composeSlots (tr : Trace w b g l r) (initial : Tree E V)
    (sub : g.vertices ⊆ initial.vertices) (q : F → V × V) (out : Exterior g b q)
    (v : F → W)
    (base : Subtype (active r : E ⊕ F → Prop) →
      Subtype (names initial r) × Subtype (names initial r))
    (hb : ∀ i, Same ((base i).map Subtype.val Subtype.val) (Sum.elim r.ends q i.val)) :
    let ev := readSlot (names initial r) (l.map Prod.fst)
    let ee := readSlot (active r) (removed F l)
    ∃ p : Slots (Subtype (active r)) (removed F l) →
        Slots (Subtype (names initial r)) (l.map Prod.fst) ×
        Slots (Subtype (names initial r)) (l.map Prod.fst),
      ∃ L : Lift base (fun i => Sum.elim w v i.val) p (fun i => Sum.elim w v (ee i)),
        L.vertex = carrySlot (names initial r) (l.map Prod.fst) ∧
        (∀ i, Same ((p i).map ev ev) (Sum.elim g.ends q (ee i))) ∧
        (∀ s i, L.up s i ↔ ∀ a, i = carrySlot (active r) (removed F l) a → s a) ∧
        ∀ s a, L.down s a = s (carrySlot (active r) (removed F l) a) := by
  induction tr with
  | stop =>
    refine ⟨base,reframe _ Function.injective_id (fun i => .inl rfl),rfl,hb,?_,fun _ _ => rfl⟩
    intro s i
    exact ⟨fun h a e => (show i = a from e) ▸ (show s i from h),fun h => h i rfl⟩
  | @alone t x l r hc hx h tail ih =>
    obtain ⟨p,L,hv,he,hu,hd⟩ := ih ((Finset.erase_subset x t.vertices).trans sub)
      (fun z hz => out z (Finset.mem_erase.mp hz).2) base hb
    let u := fun i => (p i).map some some
    refine ⟨u,L.thenLift (reframe (p := p) (q := u) _ (f := some) (fun _ _ eq => Option.some.inj eq) (fun _ => .inl rfl)),?_,he,hu,hd⟩
    exact congrArg (fun f => some ∘ f) hv
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    let u := contract t i hi x y ends
    have su : u.vertices ⊆ initial.vertices := (Finset.erase_subset x t.vertices).trans sub
    obtain ⟨p,L,hv,he,hu,hd⟩ := ih su
      (fun z hz => out z (Finset.mem_erase.mp hz).2) base hb
    let f := readSlot (names initial r) (l.map Prod.fst)
    let e := readSlot (active r) (removed F l)
    let a := fun j => Sum.elim t.ends q (e j)
    have cx := Finset.mem_filter.mp (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)
    obtain ⟨mem,nb⟩ := Finset.mem_sdiff.mp cx.1
    have away := out x mem nb
    have dy : y ∈ t.vertices ∧ y ≠ x := by
      have m := t.inside i hi
      have d := distinct t i hi
      rcases ends with eq|eq <;> rw [eq] at m d <;> simp at m d <;> grind
    have hy : ∃ z, f z = y :=
      ((tail.vertexPeels initial su).spec.2 y).mp (.inl (Finset.mem_erase.mpr ⟨dy.2,dy.1⟩))
    have orient (j) : Same ((p j).map f f) ((a j).map (squash x y) (squash x y)) := by
      have eq : Sum.elim u.ends q (e j) = (a j).map (squash x y) (squash x y) := by
        unfold a
        cases e j with
        | inl => rfl
        | inr k => ext <;> simp [squash,(away k).1,(away k).2]
      rw [← eq]
      exact he j
    have spec := (tail.edgePeels (F := F)).spec
    have inc (j) (hj : (a j).1 = x ∨ (a j).2 = x) :
        ∃ k, e j = .inl k ∧ k ∈ incident t x ∧ k ≠ i := by
      have m : active u (e j) := (spec.2 _).mpr ⟨j,rfl⟩
      unfold a at hj
      cases eq : e j with
      | inl k =>
        rw [eq] at m hj
        obtain ⟨ne,mk⟩ := Finset.mem_erase.mp (show k ∈ t.edges.erase i from m)
        exact ⟨k,rfl,Finset.mem_filter.mpr ⟨mk,hj⟩,ne⟩
      | inr k => rw [eq] at hj; exact (not_or.mpr (away k) hj).elim
    have ok (j) (hj : (a j).1 = x ∨ (a j).2 = x) :
        (a j).1 ≠ (a j).2 ∧ Sum.elim w v (e j) ≤ w i ∧
        ∀ k, (a k).1 = x ∨ (a k).2 = x → k = j := by
      obtain ⟨z,ez,mz,nz⟩ := inc j hj
      refine ⟨?_,?_,?_⟩
      · unfold a; rw [ez]; exact distinct t z (Finset.mem_filter.mp mz).1
      · rw [ez,pick]; exact ((strongest_spec t w x h).2 z mz).1
      intro k hk
      obtain ⟨z',ez',mz',nz'⟩ := inc k hk
      apply spec.1
      change e k = e j
      rw [ez',ez,onlyOther cx.2 (show i ∈ incident t x by
        rw [pick]; exact (strongest_spec t w x h).1) mz nz mz' nz']
    obtain ⟨p',M,mv,mu,md,fresh,old⟩ :=
      restoreSlots (Ne.symm dy.2) f hy p a (fun j => Sum.elim w v (e j)) (w i) orient ok
    have weights : (fun j => Sum.elim w v
        (readSlot (active r) (removed F ((x,some i)::l)) j)) =
        score (fun j => Sum.elim w v (e j)) (w i) := by
      apply funext
      intro j
      change Option (Slots (Subtype (active r)) (removed F l)) at j
      cases j <;> rfl
    intro ev ee
    unfold ee
    rw [weights]
    refine ⟨p',L.thenLift M,?_,?_,?_,?_⟩
    · change M.vertex ∘ L.vertex = _
      rw [mv,hv]; rfl
    · rintro (_|j)
      · change Same ((p' none).map (pop x f) (pop x f)) (t.ends i)
        rw [fresh]
        rcases ends with eq|eq <;> simp [Same,eq]
      · exact old j
    · intro s j
      change M.up (L.up s) j ↔ _
      rw [mu]
      change Option (Slots (Subtype (active r)) (removed F l)) at j
      cases j with
      | none => exact ⟨fun _ _ h => (by cases h),fun _ => trivial⟩
      | some j =>
        change L.up s j ↔ ∀ a, some j = some (carrySlot _ _ a) → s a
        simp only [Option.some_inj,hu]
    · intro s z
      change L.down (M.down s) z = _
      rw [hd,md]; rfl

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.composeSlots

namespace URMForestLift.Reduction

variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

/-- Retain the original order of each pair at the base of the stack. -/
theorem Trace.slotBase (tr : Trace w b g l r) (q : F → V × V) (out : Exterior g b q) :
    ∃ base : Subtype (active r : E ⊕ F → Prop) →
        Subtype (names g r) × Subtype (names g r),
      ∀ i, (base i).map Subtype.val Subtype.val = Sum.elim r.ends q i.val := by
  have inside (i : Subtype (active r : E ⊕ F → Prop)) :
      names g r (Sum.elim r.ends q i.val).1 ∧ names g r (Sum.elim r.ends q i.val).2 := by
    rcases i with ⟨j|k,h⟩
    · exact ⟨.inl (r.inside j h).1,.inl (r.inside j h).2⟩
    · exact tr.exteriorNames out k
  exact ⟨fun i => (⟨_,(inside i).1⟩,⟨_,(inside i).2⟩),fun _ => rfl⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.slotBase
