import HasseViewIndex
import HasseAffineDrive

/-! The same producer as the action recorder. A consumer can retain
all the views or use one at a time. Both work without a supplied clock. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L A : Type} [DecidableEq K] {P : Program K L} {l : L} {v : File K}

private theorem next_file (eq : MatchPC L) (depth : ℕ) (h : Finishes P (some l) v) :
    Finishes P (offer P eq depth l v).2.1 (offer P eq depth l v).2.2.1 := by
  rw [offer_eq]
  exact h.after (advance_ok P eq depth l v).1

private theorem next_shorter (eq : MatchPC L) (depth : ℕ) (h : Finishes P (some l) v)
    (q : Finishes P (offer P eq depth l v).2.1 (offer P eq depth l v).2.2.1) :
    (Classical.choose q).length < (Classical.choose h).length := by
  revert q
  rw [offer_eq]
  intro q
  exact Finishes.smaller (eq := eq) (depth := depth) h q

def driveViews (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (see : A → TileView K L → A) :
    A → (pc : Option L) → (w : File K) → Finishes P pc w → State K L A
  | a,none,w,_ => ⟨none,w,a⟩
  | a,some j,w,h =>
    let y := offer P eq depth j w
    let x := viewTile P eq j w y.2.2.2 y.1
    driveViews P eq depth see (see a x) y.2.1 y.2.2.1 (next_file eq depth h)
termination_by _ _ _ h => (Classical.choose h).length
decreasing_by exact next_shorter eq depth h (next_file eq depth h)

/-- A single sequence represents every observation. Forgetting the
files recovers the original recorder, even before expansion. -/
theorem driveViews_spec (eq : MatchPC L) (depth : ℕ) (pc : Option L) (v : File K)
    (h : Finishes P pc v) :
    ∃ (xs : List (TileView K L)) (w : File K),
      (∀ x ∈ xs, x.tile.Solid) ∧
      Linked P (cfg pc (memory v 0)) (xs.flatMap fun x => x.edges P) (cfg none (memory w 0)) ∧
      (∀ (B : Type) (see : B → TileView K L → B) (a : B),
        driveViews P eq depth see a pc v h = ⟨none,w,xs.foldl see a⟩) ∧
      (∀ (B : Type) (see : B → Tile → B) (a : B),
        drive P eq depth see a pc v h = ⟨none,w,(xs.map TileView.tile).foldl see a⟩) := by
  match pc, h with
  | none, h =>
    refine ⟨[],v,by simp,rfl,?_,?_⟩
    · intros; rw [driveViews]; rfl
    · intros; rw [drive]; rfl
  | some j, h =>
    let y := advance P eq depth j v
    let x := nextView P eq depth j v
    have next : Finishes P y.1 y.2.1 := h.after (advance_ok P eq depth j v).1
    obtain ⟨xs,w,solid,path,views,plain⟩ := driveViews_spec eq depth y.1 y.2.1 next
    obtain ⟨same,good,first⟩ := nextView_ok P eq depth j v
    refine ⟨x :: xs,w,?_,?_,?_,?_⟩
    · intro z mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact good
      · exact solid z tail
    · rw [List.flatMap_cons]
      exact first.append path
    · intro B see a
      rw [driveViews,List.foldl_cons]
      have result (r : Jump K L) (e : r = y) (q : Finishes P r.1 r.2.1) :
          driveViews P eq depth see (see a x) r.1 r.2.1 q =
            ⟨none,w,xs.foldl see (see a x)⟩ := by
        subst r
        exact views B see (see a x)
      exact result _ (offer_eq P eq depth j v) (next_file eq depth h)
    · intro B see a
      rw [drive,List.map_cons,List.foldl_cons]
      have tile : x.tile = y.2.2 := same
      rw [tile]
      exact plain B see (see a y.2.2)
termination_by (Classical.choose h).length
decreasing_by exact Finishes.smaller (eq := eq) (depth := depth) h next

end HasseCounting.Stack.Replay.Batch
