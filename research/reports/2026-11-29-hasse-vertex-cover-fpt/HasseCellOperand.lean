import HasseRowBranch

/-! Read the extra old cell for (C). Keep the slot for the sampled
column, consume the row digits and discard the temporary rank. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w h t : ℕ} {s : Store Reg}

/-- The ranks and table reader use only these seven low stacks. -/
structure CellPorts (s : Store Reg) : Prop where
  idx : s (work 27) = []
  count : s (work 28) = []
  buf : s (work 29) = []
  scratch : s (work 30) = []
  rank : s (work 31) = []
  left : s (work 32) = []
  right : s (work 33) = []

theorem cellPorts_of_reach (I : HasseVertexCoverFPT.Input) (j t : ℕ)
    (rest : List ℕ) (out : List Bool) {d A l q v}
    (reach : BankReach (BankSeed I j t rest out) w d A l q v) : CellPorts v := by
  induction reach with
  | root h => cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | zero _ _ ih =>
    exact ⟨ih.idx,ih.count,ih.buf,ih.scratch,ih.rank,ih.left,ih.right⟩
  | scalar _ _ ih =>
    exact ⟨ih.idx,ih.count,ih.buf,ih.scratch,ih.rank,ih.left,ih.right⟩
  | cell _ _ _ _ _ _ ih =>
    exact ⟨ih.idx,ih.count,ih.buf,ih.scratch,ih.rank,ih.left,ih.right⟩

def extraCell : Flow Reg :=
  .seq (copyAll (work 55) (work 27) tmp) <|
  .seq (moveWord (work 54) (work 3) tmp) <|
  .seq fetchInitial (dropAll (work 31))

def extraCost (M r W : ℕ) :=
  let L := (M+1)^r
  2*M+2 + (2*(M+r)+2 + (rankCost M r + (Layout.mulUCost L M + readCost (L*M+M) W) + (L+1)))

theorem extraCell_runs (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (p : Dot.Workspace s w) (ready : SweepReady M r s) (cp : CellPorts s)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (empty : s total = []) (free : s (work 54) = [])
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (k : Fin M) :
    RunsLE extraCell (decoded s x k.val)
      (s[work 55 ↦ unary k.val][total ↦ enc (w+1) (f x k)]) (extraCost M r (w+1)) := by
  let v := s[work 55 ↦ unary k.val]
  let u := v[work 27 ↦ unary k.val]
  let i := (blocks M r).idxOf x
  have le : i ≤ (M+1)^r :=
    (List.idxOf_lt_length_iff.mpr (blocks_mem.mpr ok)).le.trans (bankOrder_length _ _ _)
  have copy := Layout.copyU_runs (X := work 55) (Y := work 27) (T := tmp)
    (by decide) (s := decoded s x k.val) (x := k.val) (y := 0) rfl cp.idx p.temp rfl
  let a0 := (decoded s x k.val)[work 27 ↦ unary k.val]
  have move := moveWord_runs (A := work 54) (B := work 3) (T := tmp)
    (by decide) (ulist (digitsOf x)) (s := a0) rfl p.temp
  have start : a0[work 54 ↦ []] = u := by
    funext q
    by_cases hq : q = work 54
    · subst q; exact free.symm
    simp [a0,u,v,decoded,Function.update_apply,hq]
  rw [show a0 (work 3) = [] from ready.empty,List.append_nil,start] at move
  have sweep : SweepReady M r u := by
    refine ⟨ready.empty,ready.bound,ready.count,?_⟩
    intro b lo hi
    have a : b ≠ 55 := by omega
    have c : b ≠ 27 := by omega
    simp [u,v,a,c,ready.scratch b lo hi]
  have table : u (cellsOn false).tab = cellWords (w+1) (bankValues f (blocks M r) ++ old) := by
    rw [cellWords_append]
    exact bank
  let cell : Unknown (Alphabet r) (Fin M) := (k,⟨x,by simpa using ok⟩)
  have rd := fetchLevel_runs f cell (older := old) (w := w+1) sweep
    ⟨⟨table,rfl,p.width,cp.count,cp.buf,cp.scratch⟩,cp.rank,ready.bound,cp.left,cp.right⟩
  rw [show u total = [] from empty,List.append_nil] at rd
  let z := (withRank u i)[work 27 ↦ []][total ↦ enc (w+1) (f x k)]
  have clear := Layout.dropU_runs (A := work 31) (s := z) (a := i) rfl
  refine (copy.seq ((move.le le_rfl).seq (rd.seq clear))).congr rfl ?_ ?_
  · funext b
    by_cases a : b = work 27
    · subst b; exact cp.idx.symm
    by_cases hq : b = work 31
    · subst b; exact cp.rank.symm
    simp [z,u,v,withRank,Function.update_apply,a,hq]
  · have len := digitsSize x ok
    have small := k.isLt.le
    change 2*k.val+2 + (2*(ulist (digitsOf x)).length+2 +
      (rankCost M r + (Layout.mulUCost i M + readCost (i*M+k.val) (w+1)) + (i+1))) ≤ _
    unfold extraCost Layout.mulUCost readCost
    dsimp only
    gcongr

/-- Borrow a unary register while a primitive uses its usual wiring.
The displaced number goes to an empty stack and is restored on exit. -/
def borrow (X Y T : Reg) : Flow Reg := .seq (moveAll X T) (moveAll Y X)
def repay (X T : Reg) : Flow Reg := .seq (dropAll X) (moveAll T X)

def borrowed (s : Store Reg) (X T : Reg) (x y : ℕ) := s[T ↦ unary x][X ↦ unary y]

theorem borrow_runs {X Y T : Reg} (h : [X,Y,T].Nodup) {x : ℕ}
    (hx : s X = unary x) (hy : s Y = []) (ht : s T = []) (y : ℕ) :
    RunsLE (borrow X Y T) (s[Y ↦ unary y]) (borrowed s X T x y) (x+1+(y+1)) := by
  nodup_ne h
  have first := moveAll_eq (A := X) (B := T) (by assumption) (unary x)
    (s := s[Y ↦ unary y]) (by simp [*])
  rw [reverse_unary,length_unary,show (s[Y ↦ unary y]) T = [] by simp [*],List.append_nil] at first
  let v := s[Y ↦ unary y][X ↦ []][T ↦ unary x]
  have second := moveAll_eq (A := Y) (B := X) (by assumption) (unary y)
    (s := v) (by simp [v,*])
  rw [reverse_unary,length_unary,show v X = [] by simp [v,*],List.append_nil] at second
  refine ((first.seq second).le le_rfl).congr rfl ?_ le_rfl
  funext i
  simp only [v,borrowed]
  chain_at i [X,Y,T]

theorem repay_runs {X T : Reg} (h : X ≠ T) {x : ℕ}
    (hx : s X = unary x) (ht : s T = []) (y : ℕ) :
    RunsLE (repay X T) (borrowed s X T x y) s (y+1+(x+1)) := by
  have first := Layout.dropU_runs (A := X) (a := y) (s := borrowed s X T x y) (by simp [borrowed])
  let u := (borrowed s X T x y)[X ↦ []]
  have second := moveAll_eq h.symm (unary x) (s := u) (by simp [u,borrowed,h.symm])
  rw [reverse_unary,length_unary,show u X = [] by simp [u],List.append_nil] at second
  refine (first.seq (second.le le_rfl)).congr rfl ?_ le_rfl
  funext i
  simp only [u,borrowed]
  chain_at i [X,T]

end HasseCounting.Stack.SampleSweep.SystemTables
