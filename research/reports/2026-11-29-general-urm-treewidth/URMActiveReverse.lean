import URMForcedSelection

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {w : Sym2 V → ℤ} {f : V → Fin (t+1)} {p q z : Bundle (t+1)} {x : V}

/-- At a bag, compare the active slots with the endpoints of the
*global* matching. Its local restriction controls coverage instead. -/
def Aligned (M : Finset (Sym2 V)) (s : Finset V) (f : V → Fin (t+1))
    (p : Bundle (t+1)) :=
  ∀ i ∈ s, activity p.state (f i) = true ↔ i ∈ satVerts M

theorem align_add {s : Finset V} (fit : InjectiveOnBag (insert x s) f)
    (fresh : x ∉ s) (hq : q ∈ Bundle.add (f x) p) :
    Aligned M (insert x s) f q ↔ Aligned M s f p ∧
      (activity q.state (f x) = true ↔ x ∈ satVerts M) := by
  have old (i) (hi : i ∈ s) : activity q.state (f i) = activity p.state (f i) := by
    have ne : f i ≠ f x := fun e =>
      fresh ((fit i (mem_insert_of_mem hi) x (mem_insert_self _ _) e) ▸ hi)
    unfold Bundle.add at hq
    split at hq
    · simp at hq
    rcases List.mem_cons.mp hq with rfl|hq
    · rfl
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    change activity (key (Introduce.activate p.state.2.2 (f x) c)) (f i) = _
    rw [key_active]
    simp [Introduce.activate,ne,activity]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,h x (mem_insert_self _ _)⟩
    rw [← old i hi]
    exact h i (mem_insert_of_mem hi)
  · rintro ⟨child,new⟩ i hi
    rcases mem_insert.mp hi with rfl|mem
    · exact new
    · rw [old i mem]
      exact child i mem

theorem align_edge (i j : Fin (t+1)) (r a : Bool) (v : ℤ) (s : Finset V)
    (hq : q ∈ Bundle.insertEdge i j r a v p) :
    Aligned M s f q ↔ Aligned M s f p := by
  have step (take : Bool) (delta : ℤ) (d : ℕ) (mem : q ∈ Bundle.offer i j take delta d p) :
      activity q.state = activity p.state := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact (key_active _).trans (Edge.read _ _ _ _ (of_toList he)).2.active
  have eq : activity q.state = activity p.state := by
    unfold Bundle.insertEdge at hq
    rcases List.mem_append.mp hq with no|yes
    · split at no
      · simp at no
      · exact step false 0 0 no
    · split at yes
      · exact step true v 1 yes
      · simp at yes
  unfold Aligned
  rw [eq]

theorem align_join {s d : Finset V} (same : s = d) (hz : z ∈ Bundle.merge p q) :
    Aligned M s f z ↔ Aligned M s f p ∧ Aligned M d f q := by
  obtain ⟨c,_,hc⟩ := List.mem_filterMap.mp hz
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨compat,read⟩ := RowJoin.read _ _ c he
  have left : activity (Bundle.combine p q c e).state = activity p.state :=
    (key_active _).trans read.active
  have right : activity q.state = activity p.state := funext fun i => (compat i).2.1
  unfold Aligned
  rw [left,right,← same,and_self]

theorem forced_good (a : Input V) (td : NiceTD V)
    (hp : p ∈ Bundle.expand (schedule a td f)) : Good p.state := by
  have mem : Bundle.read (0 : ℤ) p ∈ URMChoice.histories (compile (0 : ℤ) (schedule a td f)) := by
    rw [← (Bundle.expansion (0 : ℤ) _).2]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  exact history_good (0 : ℤ) _ _ mem

/-- No edge outside this child can cover the vertex about to disappear.
In any surviving drop, coverage therefore recovers its *old* activity
exactly, even though the parent slot is empty and might later be reused. -/
theorem dropping_vertex (h : td.SubtreeValid G t) (hm : IsMatching G M)
    (fit : InjectiveOnBag td.bag f) (hx : x ∈ td.bag)
    (localEdge : ∀ y, s(x,y) ∈ M → s(x,y) ∈ td.introEdges)
    (hp : p ∈ Bundle.expand (schedule (fixedInput w M) td f))
    (hq : q ∈ Bundle.drop (f x) p) :
    activity p.state (f x) = true ↔ x ∈ satVerts M := by
  obtain ⟨e,he,_⟩ := List.mem_map.mp hq
  have test := (Forget.read p.state.2.2 (f x) (of_toList he)).1
  have cov := (forced_selection h f fit hp).1.bits.at_vertex fit hx
  constructor
  · intro act
    obtain ⟨i,hi,touch⟩ := mem_satVerts.mp (cov.mp (test act))
    exact mem_satVerts.mpr ⟨i,(mem_inter.mp hi).1,touch⟩
  · intro act
    obtain ⟨y,hy,_⟩ := hm.exists_partner act
    have hit := cov.mpr (mem_satVerts.mpr ⟨_,mem_inter.mpr ⟨hy,localEdge y hy⟩,by simp⟩)
    cases eq : activity p.state (f x) with
    | true => rfl
    | false =>
      have clear := ((forced_good _ _ hp).1.unused (f x) eq).1
      exact (Bool.false_ne_true (clear.symm.trans hit)).elim

theorem align_drop {g : V → Fin (t+1)} {s : Finset V}
    (fit : InjectiveOnBag s g) (hx : x ∈ s)
    (same : ∀ i ∈ s.erase x, g i = f i)
    (old : activity p.state (g x) = true ↔ x ∈ satVerts M)
    (hq : q ∈ Bundle.drop (g x) p) :
    Aligned M (s.erase x) f q ↔ Aligned M s g p := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  have bits : activity (key e.2.2.1) = Forget.clear (g x) (activity p.state) :=
    (key_active _).trans (Forget.read p.state.2.2 (g x) (of_toList he)).2.active
  have stay (i) (hi : i ∈ s.erase x) :
      activity (key e.2.2.1) (f i) = activity p.state (g i) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have sep : g i ≠ g x := fun eq => ne (fit i mem x hx eq)
    rw [bits,← same i hi,Forget.clear,if_neg sep]
  constructor
  · intro parent i hi
    by_cases eq : i = x
    · subst i
      exact old
    · have mem : i ∈ s.erase x := mem_erase.mpr ⟨eq,hi⟩
      rw [← stay i mem]
      exact parent i mem
  · intro child i hi
    exact (iff_of_eq (congrArg (· = true) (stay i hi))).trans (child i (mem_erase.mp hi).2)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.align_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.align_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.align_join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.dropping_vertex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.align_drop
