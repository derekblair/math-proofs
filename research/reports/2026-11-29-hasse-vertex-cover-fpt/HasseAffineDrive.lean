import HasseAffinePass

/-! Use the length of the remaining literal log solely in the
termination proof. At runtime even the number of tiles is unknown. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L A : Type} [DecidableEq K] {P : Program K L}
    {pc : Option L} {v : File K} {eq : MatchPC L} {depth : ℕ}

def Finishes (P : Program K L) (pc : Option L) (v : File K) : Prop :=
  ∃ es, ∃ t, Linked P (cfg pc (memory v 0)) es (cfg none t)

theorem Finishes.after {j : Option L} {w : File K} {zs : List ℕ}
    (h : Finishes P pc v)
    (path : Follows P pc (memory v 0) j (memory w 0) zs) :
    Finishes P j w := by
  obtain ⟨es,t,full⟩ := h
  obtain ⟨tail,_,more⟩ := path.cut full
  exact ⟨tail,t,more⟩

theorem Finishes.smaller {l : L} (h : Finishes P (some l) v)
    (q : Finishes P (advance P eq depth l v).1 (advance P eq depth l v).2.1) :
    (Classical.choose q).length < (Classical.choose h).length := by
  obtain ⟨_,full⟩ := Classical.choose_spec h
  obtain ⟨_,rest⟩ := Classical.choose_spec q
  have step := advance_ok P eq depth l v
  obtain ⟨tail,split,more⟩ := step.1.cut full
  have same := (more.unique rest rfl rfl).1
  have size := congrArg List.length split
  rw [same,List.length_map,List.length_append,List.length_map] at size
  have pos : 0 < (advance P eq depth l v).2.2.expand.length := step.2
  omega

def drive (P : Program K L) (eq : MatchPC L) (depth : ℕ) (observe : A → Tile → A) :
    A → (pc : Option L) → (v : File K) → Finishes P pc v → State K L A
  | a,none,w,_ => ⟨none,w,a⟩
  | a,some l,w,h =>
    let r := advance P eq depth l w
    drive P eq depth observe (observe a r.2.2) r.1 r.2.1
      (h.after (advance_ok P eq depth l w).1)
termination_by _ _ _ h => (Classical.choose h).length
decreasing_by exact Finishes.smaller (eq := eq) (depth := depth) h (h.after (advance_ok P eq depth l w).1)

theorem drive_eq (observe : A → Tile → A) (fuel : ℕ) (s : State K L A)
    (fin : Finishes P s.pc s.stacks)
    (halt : (walk P eq depth observe (fun _ _ => false) fuel s).pc = none) :
    drive P eq depth observe s.acc s.pc s.stacks fin =
      walk P eq depth observe (fun _ _ => false) fuel s := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨j,w,a⟩ := s
    change j = none at halt
    subst j
    change drive P eq depth observe a none w fin = _
    rw [drive,walk]
  | succ n ih =>
    obtain ⟨j,w,a⟩ := s
    cases j with
    | none =>
      change drive P eq depth observe a none w fin = _
      rw [drive,walk]
    | some l =>
      let r := advance P eq depth l w
      have next : Finishes P r.1 r.2.1 := fin.after (advance_ok P eq depth l w).1
      change drive P eq depth observe a (some l) w fin = _
      rw [drive]
      exact ih ⟨r.1,r.2.1,observe a r.2.2⟩ next halt

theorem resume_finishes (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (observe : A → Tile → A) (stop : L → File K → Bool) (fuel : ℕ) (s : State K L A)
    (fin : Finishes P s.pc s.stacks) :
    let r := walk P eq depth observe stop fuel s
    Finishes P r.pc r.stacks := by
  obtain ⟨_,path,_⟩ := walk_ok P eq depth observe stop fuel s
  exact fin.after path

end HasseCounting.Stack.Replay.Batch
