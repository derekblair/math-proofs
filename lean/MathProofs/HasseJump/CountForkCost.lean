import MathProofs.HasseJump.CountFork
import MathProofs.HasseJump.CountTipCost

/-! # Cost of both scans in a fork instruction -/

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param Frontier.Transfer
open Builder Sheets

variable {M : CostModel} {A : Type} [Code A]

private theorem pts_blank {b g : A → List ℕ} (hb : PTS M b) (hg : PTS M g) :
    PTS M fun x => blank (b x) (g x) := by
  have bits := PTS.map₂ (F := fun _ _ => false) hb (PTS.const false)
  exact ((pts_mk hg bits bits).pair (PTS.const [])).pair (hg.comp pts_classCount)

private theorem pts_advance {b c : A → List ℕ} {s : A → Packet} {t : A → Key}
    (hb : PTS M b) (hc : PTS M c) (hs : PTS M s) (ht : PTS M t) :
    PTS M fun x => advance (b x) (c x) (s x) (t x) := by
  have i : PTS M fun x => overlap (b x) (c x) :=
    PTS.filter₂ hb (pts_member (pts_up hc) PTS.snd)
  have g := pts_g (pts_project hb i hs.fst'.fst')
  have p := pts_project hc i ht.fst'
  have u := pts_expand i hb p (pts_g hs.fst'.fst')
  have test := (pts_eqN g (pts_g p)).and' (pts_compat hs.fst'.fst' u)
  have state := pts_merge hs.fst'.fst' u
  have score := Binary.pts_add hs.fst'.snd' ht.snd'
  exact test.pair ((state.pair score).pair (hs.snd'.add (g.comp pts_classCount)))

private theorem pts_consume {b c : A → List ℕ} {xs : A → List Named}
    {s : A → Packet} (k : A → Next)
    (hb : PTS M b) (hc : PTS M c) (rows : PTS M xs) (hs : PTS M s)
    (cont : PTS M fun q : A × Names × Packet => k q.1 q.2.1 q.2.2) :
    PTS M fun x => consume (b x) (c x) (xs x) (s x) (k x) := by
  have step : PTS M fun q : A × Named =>
      advance (b q.1) (c q.1) (s q.1) q.2.1 :=
    pts_advance (pts_up hb) (pts_up hc) (pts_up hs) PTS.snd.fst'
  have call := (PTS.fst.pair (PTS.snd.snd'.pair step.snd')).comp cont
  exact PTS.flatMap₂ (F := fun x (t : Named) =>
    let u := advance (b x) (c x) (s x) t.1
    bif u.1 then k x t.2 u.2 else []) rows (PTS.cond' step.fst' call (PTS.const []))

private theorem pts_finishPair {r : A → Key} {i j : A → Names} {s : A → Packet}
    (hr : PTS M r) (hi : PTS M i) (hj : PTS M j) (hs : PTS M s) :
    PTS M fun x => finishPair (r x) (i x) (j x) (s x) := by
  have same := pts_stateEq hs.fst'.fst' hr.fst'
  have eq := (hs.fst'.snd'.pair hr.snd').comp pts_numericEq
  exact PTS.cond' (same.and' eq) ((hi.pair (hj.pair hs.snd')).comp pts_productTerm)
    (PTS.const [])

theorem pts_joinLine {b c e : A → List ℕ} {xs ys : A → List Named} {r : A → Key}
    (hb : PTS M b) (hc : PTS M c) (he : PTS M e) (left : PTS M xs)
    (right : PTS M ys) (row : PTS M r) :
    PTS M fun x => joinLine (b x) (c x) (e x) (xs x) (ys x) (r x) := by
  refine pts_mark (PTS.const []) (pts_consume
    (fun x i s => consume (b x) (e x) (ys x) s (finishPair (r x) i))
    hb hc left (pts_blank hb (pts_g row.fst')) ?_)
  refine pts_consume (fun q : A × Names × Packet => finishPair (r q.1) q.2.1)
    (pts_up hb) (pts_up he) (pts_up right) PTS.snd.snd' ?_
  exact pts_finishPair (pts_up (pts_up row)) PTS.fst.snd'.fst' PTS.snd.fst' PTS.snd.snd'

end HasseJump.CountProgram.Targets
