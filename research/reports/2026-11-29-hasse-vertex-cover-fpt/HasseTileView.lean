import HasseRowView
import HasseGuidedOffer

/-! Attach the files to the original grouping. The validity theorem
uses the reader's acceptance test, including its final file check. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l : L} {v : File K} {r : Position K L} {t : Tile}

def viewTile (P : Program K L) (eq : MatchPC L) (l : L) (v : File K)
    (t : Tile) : Guide → TileView K L
  | .literal => ⟨[⟨l,v,Span.one,word (compiledLiteral P l v).2.2⟩],1⟩
  | .flat => ⟨viewRow P eq 0 t.runs l v,1⟩
  | .cycle fuel =>
    match loop P eq 0 l fuel l v with
    | none => ⟨[],0⟩
    | some (w,_) => ⟨viewRow P eq (t.count-1) t.runs l (predict v w),t.count⟩

private theorem literal_view (P : Program K L) (eq : MatchPC L) (l : L) (v : File K) :
    let y := single P l v
    let x := viewTile P eq l v y.2.2 .literal
    x.tile = y.2.2 ∧
      Linked P (cfg (some l) (memory v 0)) (x.edges P) (cfg y.1 (memory y.2.1 0)) := by
  refine ⟨rfl,?_⟩
  simp only [viewTile,single,compiledLiteral_eq]
  let a := literal (P l) v
  let ds := wordPath (P l) (word a.2.2)
  have src : memory (columnFile v ds 0 0) 0 = memory v 0 := by
    rw [columnFile_eq,power_zero]
  exact exposed_link src (literal_effect (P l) v)

theorem viewTile_ok {g : Guide} (ok : readTile P eq l v t g = some r) :
    let x := viewTile P eq l v t g
    x.tile = t ∧ Linked P (cfg (some l) (memory v 0)) (x.edges P)
      (cfg r.1 (memory r.2 0)) := by
  obtain ⟨bs,n⟩ := t
  cases g with
  | literal =>
    simp only [readTile] at ok
    split at ok
    · rename_i good
      cases ok
      obtain ⟨rfl,rfl⟩ := good
      exact literal_view P eq l v
    · contradiction
  | flat =>
    simp only [readTile] at ok
    split at ok
    · rename_i one
      subst n
      obtain ⟨bands,steps⟩ := viewRow_ok ok
      refine ⟨?_,?_⟩
      · simp only [viewTile,TileView.tile,bands]
      · change Linked P _ (rowEdges P (viewRow P eq 0 bs l v) 0 ++ []) _
        rw [List.append_nil]
        exact steps 0 le_rfl
    · contradiction
  | cycle fuel =>
    cases n with
    | zero => contradiction
    | succ m =>
      simp only [readTile] at ok
      cases first : loop P eq 0 l fuel l v with
      | none => rw [first] at ok; contradiction
      | some p =>
        obtain ⟨w,ys⟩ := p
        rw [first] at ok
        change readCycle P eq l v (predict v w) bs m = some r at ok
        simp only [viewTile,first]
        exact viewCycle_ok ok

def nextView (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L) (v : File K) :=
  let y := offer P eq depth l v
  viewTile P eq l v y.2.2.2 y.1

theorem nextView_ok (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L) (v : File K) :
    let x := nextView P eq depth l v
    let y := advance P eq depth l v
    x.tile = y.2.2 ∧ x.tile.Solid ∧
      Linked P (cfg (some l) (memory v 0)) (x.edges P) (cfg y.1 (memory y.2.1 0)) := by
  obtain ⟨same,links⟩ := viewTile_ok (offer_read P eq depth l v)
  have solid := (readTile_ok (offer_read P eq depth l v)).1
  rw [← offer_eq]
  exact ⟨same,(congrArg Tile.Solid same).mpr solid,links⟩

end HasseCounting.Stack.Replay.Batch
