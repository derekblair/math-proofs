import HassePairedRun

/-! Exact time to write the two Cramer tables. The cost of a record
depends on its addresses, the selected column and the frame dimensions.
The point, signed targets, old bank and output suffixes affect the
contents but do not occur in the clock. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction CoMoMActualStep
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w h t : ℕ} {s : Store Reg} {D : Fin M → Alphabet (r+1) → ℚ}
  {P : Alphabet (r+1) → ℤ} {m : Fin M → ℕ}

def leftTicks (w h j : ℕ) (m : Fin M → ℕ) (pos : 0 < M) (p q : Fin (order M r)) :=
  suspendTicks M r j + readBothTicks p q +
    ordinaryTicks w h m ((columnIndex M r).symm p) ((rowIndex M r pos).symm q)

def rightTicks (w h i j : ℕ) (m : Fin M → ℕ) (pos : 0 < M) (q : Fin (order M r)) :=
  let row := (rowIndex M r pos).symm q
  let u := (splitRow M r row).1
  suspendTicks M r j + readRightTicks pos q (Dot.atOffsetTicks w h m u.val) +
    scaledTicks w h i row

def recordTicks (w h i j : ℕ) (m : Fin M → ℕ) (k : Fin M) (p q : Fin (order M r)) :=
  let pos := (Nat.zero_le k.val).trans_lt k.isLt
  pairTicks M r j k.val p.val (w+1) (leftTicks w h j m pos p q) (rightTicks w h i j m pos q)

/-- The two counters run backwards. -/
def reverseVisits {n : ℕ} (f : Fin n → Fin n → ℕ) (a b : ℕ) :=
  if h : a < n ∧ b < n then
    f ⟨n-a-1,by omega⟩ ⟨n-b-1,by omega⟩
  else 0

def writerTicks (w h r i j : ℕ) (m : Fin M → ℕ) (k : Fin M) :=
  measureTicks M r j + populateTicks (order M r)
    (reverseVisits (recordTicks (r := r) w h i j m k))

def coefficients (M r h t : ℕ) (k : Fin M) (u : Alphabet r) :=
  sampleEntry h t k.val (Exec.number r u).val

def activeEntries (M r h t : ℕ) (k : Fin M) := sampleEntry h t k.val r

def ordinaryTable (r h t : ℕ) (m : Fin M → ℕ) (pos : 0 < M)
    (q p : Fin (order M r)) :=
  FrameSolve.entry (coefficients M r h t) m ((columnIndex M r).symm p)
    ((rowIndex M r pos).symm q)

def rightSide (h t i : ℕ) (m : Fin M → ℕ) (pos : 0 < M) (N : Alphabet r → ℤ)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (q : Fin (order M r)) :=
  FrameSolve.scaled m (activeEntries M r h t) N i (fun u => f u.2.val u.1)
    ((rowIndex M r pos).symm q)

private theorem scalars_exact (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (high : High s 40) (cp : CellPorts s) (hm : M ≤ 2*h+2)
    (i left j : ℕ) (hw : i ≤ w) (k : Fin M) (p q : Fin (order M r)) (c e xs ys : List Bool) :
    let pos := (Nat.zero_le k.val).trans_lt k.isLt
    let N := subTarget P
    let F := levelCell D m N
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let v := place cell p q c e xs ys
    Runs (withIndices readBoth ordinaryWord) v
      (v[a ↦ enc (w+1) (ordinaryTable r h t m pos q p)]) (leftTicks w h j m pos p q) ∧
    Runs (withIndices readRight scaledWord) v
      (v[a ↦ enc (w+1) (rightSide h t i m pos N (F i) q)]) (rightTicks w h i j m pos q) := by
  intro pos N F cell v
  let base := parked (v[work 3 ↦ []]) (tuple M r j)
  let col := (columnIndex M r).symm p
  let row := (rowIndex M r pos).symm q
  let y := splitRow M r row
  let u := liftBelow y.1
  let zeta := activeEntries M r h t
  let x := fun b : Unknown (Alphabet r) (Fin M) => F i b.2.val b.1
  let sum := FrameSolve.dot m zeta x u
  have ports : EquationFrame base M r w h t i :=
    equationFrame_at frame data high cp i left j k p q c e xs ys
  have ready : SweepReady M r (v[work 3 ↦ []]) := by
    refine ⟨rfl,ports.sweep.bound,ports.sweep.count,?_⟩
    intro b lo up
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ports.sweep.scratch _ lo up
  have dec : DecodeReady M r base :=
    ⟨ports.sweep,cp.rank,ports.high 50 (by decide),ports.high 51 (by decide),
      ports.high 53 (by decide),ports.high 54 (by decide),ports.high 55 (by decide),
      ports.high 56 (by decide)⟩
  have read := readBoth_exact dec (ports.high 57 (by decide)) (ports.high 58 (by decide))
    pos p q rfl rfl
  have ordinary := ordinaryWord_exact (m := m) (d := coefficients M r h t) ports
    frame.slots hm (fun _ _ => rfl) col row
  have hz : ∀ b, D b (active (Alphabet r)) = zeta b := fun b => data.columns b (active (Alphabet r))
  have dot := rowDotFramed_exact frame data high cp.rank hm zeta hz i left j k p q c e xs ys
    (unary (rowTag M r y.2).val) (ulist (digitsOf u.val)) u
  have right := readRight_exact dec pos q rfl (w+1) (Dot.atOffsetTicks w h m u.val) sum dot
  obtain ⟨old,eq⟩ := data.suffix
  have bank : base (work 25) = levelBits (w+1) (F i) ++ cellWords (w+1) old :=
    congrArg (levelBits (w+1) (F i) ++ ·) eq
  have target : base (work 0) = Child.packed (w+1) r N := (frame.afterScalar D).call.target
  have scaled := scaledWord_exact ports (F i) old bank hm hw N target m zeta (fun _ => rfl) row
  exact ⟨withIndices_exact ready j rfl (w+1) (ordinaryTable r h t m pos q p) read ordinary,
    withIndices_exact ready j rfl (w+1) (rightSide h t i m pos N (F i) q) right scaled⟩

/-- At each accepted outer tuple, both tables are written in exactly
the indicated time. The first table is shared by all levels and slots.
The second column substitution uses the old level in bank order. -/
theorem writer_exact (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (high : High s 40) (cp : CellPorts s) (hm : M ≤ 2*h+2)
    (i left j : ℕ) (hw : i ≤ w) (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M)
    (k : Fin M) :
    let pos := (Nat.zero_le k.val).trans_lt k.isLt
    let N := subTarget P
    let F := levelCell D m N
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
    let A := extendTable (ordinaryTable r h t m pos)
    ∃ B, Rows (rowIndex M r pos).symm (columnIndex M r).symm idx m (coefficients M r h t)
        (activeEntries M r h t) N i (fun b => F i b.2.val b.1) A B ∧
      Runs (produce pairedFlow) cell (prepared cell (order M r) w A B)
        (writerTicks w h r i j m k) := by
  intro pos N F cell idx A
  let U := ordinaryTable r h t m pos
  let R := rightSide h t i m pos N (F i)
  let B := fun q p => if (columnIndex M r).symm p = idx then R q else U q p
  have scratch := visit_scratch D frame high F i left j k
  have sweep := visit_ready (frame.afterScalar D).sweep (w+1) F i left j k
  refine ⟨extendTable B,⟨extendTable_val U,?_⟩,?_⟩
  · intro q p
    change extendTable B q p = if (columnIndex M r).symm p = idx then R q else extendTable U q p
    rw [extendTable_val,extendTable_val]
  refine produce_exact (f := reverseVisits (recordTicks (r := r) w h i j m k))
    (columnIndex M r).symm sweep scratch.high scratch.cell.temp j rfl ?_
  intro a' ha b' hb p q xs ys z
  let u : Fin (order M r) := ⟨p,by unfold p; omega⟩
  let v : Fin (order M r) := ⟨q,by unfold q; omega⟩
  let c := unary (a'+1)
  let e := unary (b'+1)
  let store := place cell p q c e xs ys
  let word := enc (w+1) (U v u)
  have ready : SweepReady M r (store[work 3 ↦ []]) := by
    refine ⟨rfl,sweep.bound,sweep.count,?_⟩
    intro b lo hi
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact sweep.scratch _ lo hi
  have first := (scalars_exact frame data high cp hm i left j hw k u v c e xs ys).1
  have next : store[work 41 ↦ word ++ store (work 41)] = place cell p q c e (word ++ xs) ys := by
    funext reg
    by_cases hit : reg = work 41
    · subst reg; rfl
    simp [store,place,Function.update_apply,hit]
  have second := (scalars_exact frame data high cp hm i left j hw k u v c e (word ++ xs) ys).2
  change Runs _ (place cell p q c e (word ++ xs) ys)
    ((place cell p q c e (word ++ xs) ys)[a ↦ enc (w+1) (R v)]) _ at second
  rw [← next] at second
  have run := emitPair_exact (s := store) scratch.cell.left scratch.cell.temp scratch.temp ready
    cp.rank (scratch.high 49 (by decide)) (scratch.high 50 (by decide)) (scratch.high 51 (by decide))
    j hj ok rfl k rfl p rfl (U v u) (R v) first second
  have eq : B v u = if p = (blocks M r).idxOf (roundOffset M r j)*M+k.val then R v else U v u := by
    unfold B
    by_cases hit : (columnIndex M r).symm u = idx
    · rw [ite_eq_left hit,ite_eq_left ((column_test u idx).mpr hit)]
    · rw [ite_eq_right hit,ite_eq_right (mt (column_test u idx).mp hit)]
  change Runs pairedFlow store (place cell p q c e (enc (w+1) (extendTable U v u) ++ xs)
    (enc (w+1) (extendTable B v u) ++ ys)) _
  rw [extendTable_val,extendTable_val,eq,reverseVisits,dite_eq_left (And.intro ha hb)]
  refine run.congr ?_ rfl
  funext reg
  by_cases h₁ : reg = work 41
  · subst reg; rfl
  by_cases h₂ : reg = work 42
  · subst reg; rfl
  simp [store,place,Function.update_apply,h₁,h₂]

end HasseCounting.Stack.SampleSweep.SystemTables
