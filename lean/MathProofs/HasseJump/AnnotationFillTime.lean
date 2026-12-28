import MathProofs.HasseJump.AnnotationFill

/-! # Polynomial tabulation once the lists have been generated
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {M : CostModel} {A B X : Type} [Code A] [Code B] [Code X]

private theorem loop {xs : X → List A} {f : X × A → B} (l : PTS M xs) (h : PTS M f) :
    PTS M fun x => (xs x).map fun a => f (x,a) :=
  PTS.map₂ (F := fun x a => f (x,a)) l h

theorem pts_address {u : X → Pool} {s : X → Entry ℕ} (p : PTS M u) (q : PTS M s) :
    PTS M fun x => address (u x) (s x) :=
  (p.fst'.pair (p.snd'.fst'.pair q)).comp time_entry.locateTime

theorem pts_flagsData : PTS M flagsData := by
  have z : PTS M fun x : ((Pool × ℕ) × Bool) × Bool => x := PTS.ident
  have name := z.fst'.fst'.snd'.pair (z.fst'.snd'.pair z.snd')
  have code := pts_address z.fst'.fst'.fst' ((name.comp pts_startData).pair (PTS.const true))
  exact loop (PTS.range' PTS.fst) (loop (PTS.const [false,true]) (loop (PTS.const [false,true]) code))

theorem pts_cellsData : PTS M cellsData := by
  have z : PTS M fun x : ((Pool × Mask) × ℕ) × ℕ => x := PTS.ident
  have key := z.fst'.fst'.snd'.pair (z.fst'.snd'.pair z.snd')
  have bit := (z.fst'.fst'.fst'.fst'.pair key).comp pts_hasPair
  exact loop PTS.snd.snd' (loop (PTS.range' PTS.fst.fst')
    (loop (PTS.range' PTS.fst.fst'.fst') bit))

theorem pts_changes (link : Bool) : PTS M (changes link) := by
  have z : PTS M fun x : ((Pool × ℕ) × ℕ) × Entry ℕ => x := PTS.ident
  have u := z.fst'.fst'.fst'
  have cmd := u.fst'.pair (z.fst'.fst'.snd'.pair z.fst'.snd')
  have code := pts_address u ((cmd.pair z.snd').comp (pts_changeData link))
  exact loop (PTS.range' PTS.fst) (loop (PTS.range' PTS.fst.fst')
    (loop PTS.fst.fst'.snd'.fst' code))

theorem pts_unions : PTS M unions := by
  have z : PTS M fun x : (((Pool × Entry ℕ) × Entry ℕ) × Mask) × Mask => x := PTS.ident
  have u := z.fst'.fst'.fst'.fst'
  have both := z.fst'.fst'.fst'.snd'.pair z.fst'.fst'.snd'
  have cmd := u.fst'.pair (z.fst'.snd'.pair (z.snd'.pair both))
  have code := pts_address u (cmd.comp pts_forkData)
  exact loop PTS.snd.fst' (loop PTS.fst.snd'.fst'
    (loop PTS.fst.fst'.snd'.snd' (loop PTS.fst.fst'.fst'.snd'.snd' code)))

theorem pts_fill : PTS M fill := by
  have u : PTS M fun x : Pool => x := PTS.ident
  have rs : PTS M fun z : Pool × Entry ℕ => address z.1 z.2 := pts_address PTS.fst PTS.snd
  have ps : PTS M fun z : Pool × Mask => panelId z.1 z.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.snd'.pair PTS.snd)).comp time_mask.locateTime
  have ids := (loop u.snd'.fst' rs).pair (loop u.snd'.snd' ps)
  have ok : PTS M endBit := PTS.snd.and' (PTS.fst.comp pts_finalTest)
  have info := ids.pair ((pts_address u (PTS.const (initData none))).pair
    (u.snd'.fst'.comp (PTS.map' ok)))
  exact info.pair ((pts_flagsData.pair pts_cellsData).pair
    (((pts_changes false).pair (pts_changes true)).pair pts_unions))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
