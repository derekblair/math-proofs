import MathProofs.HasseJump.ExpressionExteriorScreenTime
import MathProofs.HasseJump.ExpressionChain

/-! # Preserve the exact solver output with polynomial cost on failure

Send a fixed instance to the search on a rejected guide. Restore the
failure code using the original order size. No rejected guide has to
pay for a trial at its last palette.
-/

namespace HasseJump.Clique.Search.Exterior.Screen
open HasseTreedepth Param Slots.Syntax

variable (d : Bool)

def redirect (q : Input) : Input := bif viable d q then q else (Parts.chain 0,[])

def restore (q : Input × Source) : Source :=
  let n := q.1.1.code.N
  bif viable d q.1 then q.2 else (n+1,n,[])

theorem recover (q : Input) : restore d (q,solve d (redirect d q)) = solve d q := by
  cases v : viable d q with
  | true => simp only [restore,redirect,v,Bool.cond_true]
  | false =>
    have no := mt (viable_iff (d := d) (q := q)).mpr (show viable d q ≠ true by simp [v])
    have e := (failure_iff d q).mpr no
    obtain ⟨le,ok⟩ := stopped d q
    rw [stop,Bool.or_eq_true,wins_iff,decide_eq_true_eq] at ok
    have top := Nat.le_antisymm le (ok.resolve_left fun h => no ⟨_,h⟩)
    have f : solve d q = (winner d q,q.1.code.N,(solve d q).2.2) := rfl
    simp only [restore,v,Bool.cond_false]
    exact (f.trans (by rw [top,e])).symm

def palette (q : Input) := bif viable d q then winner d q else 0

theorem small (q : Input) :
    volume (winner d (redirect d q)) ≤ volume (palette d q) + volume 1 := by
  cases v : viable d q with
  | true =>
    simp only [palette,redirect,v,Bool.cond_true]
    exact Nat.le_add_right _ _
  | false =>
    simp only [palette,redirect,v,Bool.cond_false]
    exact (volume_mono (stopped d (Parts.chain 0,[])).1).trans (Nat.le_add_left _ _)

def cost (q : Input) := volume (palette d q) + csize q

theorem guarded (M : CostModel) : Within M (cost d) (solve d) := by
  have n : PTS M fun q : Input => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have ok : PTS M (viable d) := pts_test d PTS.fst PTS.snd n
  have start : Within M (cost d) (fun q => q) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_left _ _)
  have send : PTS M (redirect d) := PTS.cond' ok PTS.ident (PTS.const (Parts.chain 0,[]))
  have sent := start.post send
  have cap : PolyIn (fun q => volume (palette d q)) (cost d) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have lim : PolyIn (fun q => effort d (redirect d q)) (cost d) :=
    ((cap.add (PolyIn.const (volume 1))).mono (small d)).add sent.2
  have call := sent.comp (time d M) lim
  have rejected : PTS M fun q : Input => (q.1.code.N+1,q.1.code.N,([] : Tape)) :=
    (n.add (PTS.const 1)).pair (n.pair (PTS.const []))
  have finish : PTS M (restore d) := PTS.cond' (pts_up ok) PTS.snd (pts_up rejected)
  have eq : (fun q => restore d (q,solve d (redirect d q))) = solve d := funext (recover d)
  rw [← eq]
  exact (start.pair call).post finish

theorem by_estimate (M : CostModel) :
    Within M (fun q => volume (estimate d q) + csize q) (solve d) := by
  have le (q : Input) : palette d q ≤ estimate d q := by
    cases e : viable d q with
    | false => simp [palette,e]
    | true =>
      obtain ⟨_,h⟩ := viable_iff.mp e
      simpa only [palette,e,Bool.cond_true] using (bounds (q := q) h).1
  have lim : PolyIn (cost d) (fun q => volume (estimate d q) + csize q) :=
    PolyIn.self.mono fun q => Nat.add_le_add_right (volume_mono (le q)) _
  obtain ⟨⟨t,run,a⟩,b⟩ := guarded d M
  exact ⟨⟨t,run,PolyIn.comp (f := id) a lim⟩,PolyIn.comp (f := id) b lim⟩

end HasseJump.Clique.Search.Exterior.Screen
