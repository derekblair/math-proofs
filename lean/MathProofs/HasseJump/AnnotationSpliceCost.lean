import MathProofs.HasseJump.AnnotationSplice

/-! # Cost of the numerical fork

The environment of the relabelling rule retains the outer occupied
labels. Each slot test scans this one list, including at deeper levels.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {M : CostModel} {K : Type} [Code K]

theorem pts_branchRule (b : Bool) :
    PTS M fun s : StoreData (Ports K) => (branchRule b).applyStore s := by
  have r : RuleTime M fun _ : Unit => branchRule (K := K) b :=
    ⟨(PTS.const b).pair PTS.snd,fun _ => PTS.const false⟩
  exact ((PTS.const ()).pair PTS.ident).comp r.store

theorem pts_taggedPair :
    PTS M fun z : StoreData (Ports K) × StoreData (Ports K) => taggedPair z.1 z.2 :=
  ((PTS.fst.comp (pts_branchRule (K := K) false)).pair
    (PTS.snd.comp (pts_branchRule (K := K) true))).comp (pts_mergeData (K := Bool × Ports K))

abbrev TaggedPort := Bool × Ports ℕ

theorem pts_crossData (b : Bool) :
    PTS M fun z : ℕ × Mask × Mask × TaggedPort × TaggedPort =>
      crossData z.1 z.2.1 z.2.2.1 b z.2.2.2.1 z.2.2.2.2 := by
  have r : PTS M fun z : ℕ × Mask × Mask × TaggedPort × TaggedPort => z := PTS.ident
  have x := r.snd'.snd'.snd'.fst'
  have y := r.snd'.snd'.snd'.snd'
  have key := x.snd'.fst'.pair y.snd'.fst'
  have p := (r.fst'.pair (r.snd'.fst'.pair key)).comp pts_hasPair
  have q := (r.fst'.pair (r.snd'.snd'.fst'.pair key)).comp pts_hasPair
  have bits := ((PTS.const b).and' x.snd'.snd'.snd').and' y.snd'.snd'.fst'
  exact bits.and' (PTS.cond' x.fst' (PTS.cond' y.fst' (PTS.const false) q)
    (PTS.cond' y.fst' p (PTS.const false)))

abbrev SpliceEnv := ℕ × Mask × Mask × BaseData TaggedPort

theorem pts_clearData :
    PTS M fun z : SpliceEnv × TaggedPort => clearData z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 := by
  have t : PTS M fun z : (SpliceEnv × TaggedPort) × TaggedPort => z.1.1 := PTS.fst.fst'
  have i : PTS M fun z : (SpliceEnv × TaggedPort) × TaggedPort => z.1.2 := PTS.fst.snd'
  have left := (t.fst'.pair (t.snd'.fst'.pair
    (t.snd'.snd'.fst'.pair (PTS.snd.pair i)))).comp (pts_crossData true)
  have right := (t.fst'.pair (t.snd'.fst'.pair
    (t.snd'.snd'.fst'.pair (i.pair PTS.snd)))).comp (pts_crossData true)
  have used : PTS M fun z : SpliceEnv × TaggedPort => z.1.2.2.2.1 :=
    PTS.fst.snd'.snd'.snd'.fst'
  have x : PTS M fun z : SpliceEnv × TaggedPort => z.2.2 := PTS.snd.snd'
  exact x.fst'.pair ((x.snd'.fst'.and' (pts_anyB used left).not').pair
    (x.snd'.snd'.and' (pts_anyB used right).not'))

theorem time_spliceRule :
    RuleTime M fun z : SpliceEnv => spliceRule z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  refine ⟨pts_clearData,fun b => ?_⟩
  have r : PTS M fun z : SpliceEnv × TaggedPort × TaggedPort => z.1 := PTS.fst
  exact (r.fst'.pair (r.snd'.fst'.pair (r.snd'.snd'.fst'.pair PTS.snd))).comp (pts_crossData b)

theorem pts_connectData :
    PTS M fun z : ℕ × Mask × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ) =>
      connectData z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have r : PTS M fun z : ℕ × Mask × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ) =>
      z := PTS.ident
  have u := r.snd'.snd'.snd'.comp (pts_taggedPair (K := ℕ))
  have env := r.fst'.pair (r.snd'.fst'.pair (r.snd'.snd'.fst'.pair u.fst'))
  exact (env.pair u).comp time_spliceRule.store

theorem pts_forkData :
    PTS M fun z : ℕ × Mask × Mask × Entry ℕ × Entry ℕ =>
      forkData z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have r : PTS M fun z : ℕ × Mask × Mask × Entry ℕ × Entry ℕ => z := PTS.ident
  have s := r.snd'.snd'.snd'.fst'
  have t := r.snd'.snd'.snd'.snd'
  have arg := r.fst'.pair (r.snd'.fst'.pair (r.snd'.snd'.fst'.pair (s.fst'.pair t.fst')))
  have u := arg.comp pts_connectData
  have cap := (r.fst'.pair u).comp pts_roomTest
  exact u.pair (s.snd'.and' (t.snd'.and' ((arg.comp pts_guardTest).and' cap)))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
