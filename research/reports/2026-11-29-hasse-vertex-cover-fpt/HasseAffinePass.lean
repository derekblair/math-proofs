import HasseAffineProgress

/-! A streaming interpreter. The observer can keep the compressed
transcript or consume one tile at a time. Fuel limits the number of
tiles, not the number of simulated TM2 steps. -/
namespace HasseCounting.Stack.Replay.Batch

structure State (K L A : Type) where
  pc : Option L
  «stacks» : File K
  acc : A

variable {K L A : Type} [DecidableEq K]

def walk (P : Program K L) (eq : MatchPC L) (depth : ℕ) (observe : A → Tile → A)
    (stop : L → File K → Bool) : ℕ → State K L A → State K L A
  | 0, r => r
  | _+1, ⟨none,v,a⟩ => ⟨none,v,a⟩
  | n+1, ⟨some l,v,a⟩ =>
    if stop l v then ⟨some l,v,a⟩ else
    let r := advance P eq depth l v
    walk P eq depth observe stop n ⟨r.1,r.2.1,observe a r.2.2⟩

def Report (P : Program K L) (observe : A → Tile → A) (s t : State K L A) : Prop :=
  ∃ xs : List Tile, Follows P s.pc (memory s.stacks 0) t.pc (memory t.stacks 0)
    (xs.flatMap Tile.expand) ∧ xs.foldl observe s.acc = t.acc

theorem Report.refl {P : Program K L} {observe : A → Tile → A} (s : State K L A) :
    Report P observe s s := ⟨[],.nil,rfl⟩

theorem walk_ok (P : Program K L) (eq : MatchPC L) (depth : ℕ) (observe : A → Tile → A)
    (stop : L → File K → Bool) (fuel : ℕ) (s : State K L A) :
    Report P observe s (walk P eq depth observe stop fuel s) := by
  induction fuel generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => exact .refl _
    | some l =>
      rw [walk]
      split
      · exact .refl _
      · let r := advance P eq depth l v
        obtain ⟨xs,rest,last⟩ := ih ⟨r.1,r.2.1,observe a r.2.2⟩
        exact ⟨r.2.2 :: xs,(advance_ok P eq depth l v).1.append rest,last⟩

/-- The semantic result at any stopping point is an actual prefix
of any complete execution from the same start. -/
theorem Follows.cut {P : Program K L} {a b : Option L} {s t u : Store K} {zs : List ℕ}
    {es : List (Edge K L)} (path : Follows P a s b t zs)
    (full : Linked P (cfg a s) es (cfg none u)) :
    ∃ tail, es.map (Actions.edgeStamp P) = zs ++ tail.map (Actions.edgeStamp P) ∧
      Linked P (cfg b t) tail (cfg none u) := by
  obtain ⟨xs,pre,rfl⟩ := path
  suffices aux : ∀ (c : Config K L) (ys : List (Edge K L)), Linked P c xs (cfg b t) →
      Linked P c ys (cfg none u) →
      ∃ tail, ys = xs ++ tail ∧ Linked P (cfg b t) tail (cfg none u) by
    obtain ⟨tail,rfl,links⟩ := aux _ _ pre full
    exact ⟨tail,by rw [List.map_append],links⟩
  clear pre
  induction xs with
  | nil =>
    intro c ys eq rest
    change c = cfg b t at eq
    subst c
    exact ⟨ys,rfl,rest⟩
  | cons x xs ih =>
    intro c ys links rest
    cases ys with
    | nil =>
      change c = cfg none u at rest
      subst c
      have bad := links.2.1
      cases bad
    | cons y ys =>
      have same : x = y := Prod.ext (links.1.trans rest.1.symm)
        (Option.some.inj (links.2.1.symm.trans rest.2.1))
      subst y
      obtain ⟨tail,rfl,more⟩ := ih _ _ links.2.2 rest.2.2
      exact ⟨tail,rfl,more⟩

/-- With stops disabled every unit of fuel issues at least one
original instruction, unless the machine has already halted. -/
theorem walk_live (P : Program K L) (eq : MatchPC L) (depth : ℕ) (observe : A → Tile → A)
    (fuel : ℕ) (s : State K L A)
    (live : (walk P eq depth observe (fun _ _ => false) fuel s).pc ≠ none) :
    let t := walk P eq depth observe (fun _ _ => false) fuel s
    ∃ zs, Follows P s.pc (memory s.stacks 0) t.pc (memory t.stacks 0) zs ∧ fuel ≤ zs.length := by
  induction fuel generalizing s with
  | zero => exact ⟨[],.nil,le_rfl⟩
  | succ n ih =>
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => exact (live rfl).elim
    | some l =>
      let r := advance P eq depth l v
      obtain ⟨zs,rest,le⟩ := ih ⟨r.1,r.2.1,observe a r.2.2⟩ live
      have first := advance_ok P eq depth l v
      refine ⟨r.2.2.expand ++ zs,first.1.append rest,?_⟩
      have pos : 0 < r.2.2.expand.length := first.2
      rw [List.length_append]
      omega

end HasseCounting.Stack.Replay.Batch
