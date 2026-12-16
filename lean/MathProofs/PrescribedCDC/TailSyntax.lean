import Lean
import MathProofs.PrescribedCDC.TailGrid

/-!
# Input language for the thin-join certificate

The certificate names the thin rows, cuts the remaining pairs into
chunks and proposes one representative for each distinct product.
The elaborators below only produce literal data. They also tabulate
the 120 relabellings and transpose the register into grids, which the
kernel recomputes and compares before any of it is used. A wrong table
can make a test fail, but it cannot change what a test means.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail

/-- Witnesses moved by one relabelling, by register position. -/
structure Run where
  lane : Nat
  ws : List Nat

/-- Right operands `lo ≤ u < hi` against left operand `left`, in all relative
orders, inside the window of 64-row blocks `b0 ≤ B < b0+nb`. The bits of `pm`
select the translations. An exact chunk lists its witnesses by relabelling. -/
structure Chunk where
  left : Nat
  b0 : Nat
  nb : Nat
  lo : Nat
  hi : Nat
  exact : Bool
  pm : Nat
  runs : List Run

/-- The end of the window of right operands, and the chunks covering it. -/
structure Left where
  hi : Nat
  chunks : List Chunk

/-- The two nibble maps and the mask map of a relabelling. -/
structure Lane where
  c0s : List Nat
  c1s : List Nat
  mus : List Nat

instance : Inhabited Lane := ⟨⟨[], [], []⟩⟩

open Lean Elab Term Meta

private def readText (t : Syntax) : TermElabM String := do
  let .lit (.strVal text) := (← elabTermEnsuringType t (Lean.mkConst ``String)).consumeMData
    | throwError "Expected a string"
  return text

private def hexNat (s : String) : Option Nat :=
  s.foldl (fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return 16 * a + d) (some 0)

private def natList (n : Name) : MetaM (Array Nat) := do
  let mut e := (← getConstInfo n).value!
  let mut out := #[]
  while e.isAppOfArity ``List.cons 3 do
    let .lit (.natVal w) := e.appFn!.appArg!.consumeMData | throwError "Expected a numeral"
    out := out.push w
    e := e.appArg!
  unless e.isAppOf ``List.nil do throwError "Expected the end of the list"
  return out

/-- The 120 relabellings in the order of their Group.e codes: the images of
the sixteen nibbles in each coordinate and of the thirty-two masks. -/
private def laneData : Array (Array Nat × Array Nat × Array Nat) := Id.run do
  let swp (a b x : Nat) : Nat := if x == a then b else if x == b then a else x
  let mut out := #[]
  for m3 in [3:5] do
    for m2 in [2:5] do
      for m1 in [1:5] do
        for m0 in [0:5] do
          let f (i : Nat) : Nat := swp 0 m0 (swp 1 m1 (swp 2 m2 (swp 3 m3 i)))
          let comp (t u : Nat) : Nat := Id.run do
            let par := (u + (u >>> 1) + (u >>> 2) + (u >>> 3)) % 2
            let ext (j : Nat) : Nat := if j < 4 then (u >>> j) % 2 else (t + par) % 2
            let mut c := 0
            for i in [0:4] do
              c := c ||| (ext (f i) <<< i)
            return c
          let c0 := (Array.range 16).map (comp 0)
          let c1 := (Array.range 16).map (comp 1)
          let mu := (Array.range 32).map fun m => Id.run do
            let mut v := 0
            for i in [0:5] do
              v := v ||| (((m >>> f i) % 2) <<< i)
            return v
          out := out.push (c0, c1, mu)
  return out

private def natLit (xs : Array Nat) : MetaM Expr :=
  mkListLit (Lean.mkConst ``Nat) (xs.toList.map mkRawNatLit)

elab "tail_lanes%" : term => do
  let ls ← laneData.toList.mapM fun (c0, c1, mu) => do
    return mkApp3 (Lean.mkConst ``Lane.mk) (← natLit c0) (← natLit c1) (← natLit mu)
  mkListLit (Lean.mkConst ``Lane) ls

elab "tail_thin% " t:term : term => do
  let text ← readText t
  let some line := (text.splitOn "\n").head? | throwError "Empty certificate"
  let "thin" :: qs := line.splitOn " " | throwError "Expected the thin list first"
  let some ns := qs.mapM String.toNat? | throwError "Invalid thin list"
  mkListLit (Lean.mkConst ``Nat) (ns.map mkRawNatLit)

private structure Draft where
  head : Array Nat
  exact : Bool
  pm : Nat
  runs : Array Expr

elab "tail_lefts% " t:term : term => do
  let text ← readText t
  let mut lefts : Array Expr := #[]
  let mut hi : Option Nat := none
  let mut chunks : Array Expr := #[]
  let mut draft : Option Draft := none
  let shut (left : Nat) (d : Option Draft) (chunks : Array Expr) : MetaM (Array Expr) := do
    match d with
    | none => return chunks
    | some d =>
      let ex := if d.exact then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
      return chunks.push (mkAppN (Lean.mkConst ``Chunk.mk) (#[mkRawNatLit left] ++
        d.head.map mkRawNatLit ++ #[ex, mkRawNatLit d.pm,
          ← mkListLit (Lean.mkConst ``Run) d.runs.toList]))
  let close (hi : Option Nat) (chunks : Array Expr) (lefts : Array Expr) : MetaM (Array Expr) := do
    match hi with
    | none => return lefts
    | some h => return lefts.push (mkApp2 (Lean.mkConst ``Left.mk) (mkRawNatLit h)
        (← mkListLit (Lean.mkConst ``Chunk) chunks.toList))
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | ["left", h] =>
      chunks ← shut lefts.size draft chunks
      draft := none
      lefts ← close hi chunks lefts
      let some h := h.toNat? | throwError "Invalid window end"
      hi := some h
      chunks := #[]
    | ["chunk", b0, nb, lo, h, ex, pm] =>
      chunks ← shut lefts.size draft chunks
      let some [b0, nb, lo, h, ex] := [b0, nb, lo, h, ex].mapM String.toNat?
        | throwError "Invalid chunk"
      let some pm := hexNat pm | throwError "Invalid translation mask"
      draft := some ⟨#[b0, nb, lo, h], ex == 1, pm, #[]⟩
    | "run" :: f :: ws =>
      let some f := f.toNat? | throwError "Invalid relabelling"
      let some ws := ws.mapM String.toNat? | throwError "Invalid witnesses"
      let some d := draft | throwError "Run outside a chunk"
      let r := mkApp2 (Lean.mkConst ``Run.mk) (mkRawNatLit f)
        (← mkListLit (Lean.mkConst ``Nat) (ws.map mkRawNatLit))
      draft := some { d with runs := d.runs.push r }
    | _ => pure ()
  chunks ← shut lefts.size draft chunks
  lefts ← close hi chunks lefts
  mkListLit (Lean.mkConst ``Left) lefts.toList

/-- Column `i` of the thin rows: bit `t` is bit `i` of the field of thin row `t`. -/
private def thinColumns : MetaM (Array Nat) := do
  let bs ← natList `MarkedTreeCut.FivePalette.Register.Tail.blocks
  let th ← natList `MarkedTreeCut.FivePalette.Register.Tail.thin
  let mut cols : Array Nat := Array.replicate 352 0
  for t in [0:th.size] do
    let q := th[t]!
    let fld := (bs[q / 256]! >>> (352 * (q % 256))) % 2 ^ 352
    for i in [0:352] do
      if fld.testBit i then
        cols := cols.modify i (· ||| (1 <<< t))
  return cols

private def gridLit (xs : Array Nat) : Expr :=
  let strip (u : Nat) := mkAppN (Lean.mkConst ``Strip.mk) ((List.range 16).map fun v =>
    mkRawNatLit (xs[16 * u + v]!)).toArray
  mkAppN (Lean.mkConst ``Grid.mk) ((List.range 16).map strip).toArray

/-- Words `64*(120*B+e)` of a spread entry come from block `B` of the column of lane `e`. -/
private def spread (col : Nat → Nat) : Nat := Id.run do
  let mut row := 0
  for B in [0:64] do
    let mut blk := 0
    for e in [0:120] do
      blk := blk ||| (((col e >>> (64 * B)) % 2 ^ 64) <<< (64 * e))
    row := row ||| (blk <<< (7680 * B))
  return row

private def rho (L : Array Nat × Array Nat × Array Nat) (x : Nat) : Nat :=
  16 * L.1[x / 16]! + L.2.1[x % 16]!

private def reflect (y : Nat) : Nat := 16 * ((y / 16) ^^^ (y % 16)) + y % 16

elab "tail_point_columns%" : term => do
  return gridLit ((← thinColumns).extract 0 256)

elab "tail_cap_columns%" : term => do
  mkListLit (Lean.mkConst ``Nat) (((← thinColumns).extract 256 352).toList.map mkRawNatLit)

elab "tail_points%" : term => do
  let cols ← thinColumns
  return gridLit ((Array.range 256).map fun y =>
    spread fun e => cols[rho laneData[e]! (reflect y)]!)

elab "tail_caps%" : term => do
  let cols ← thinColumns
  mkListLit (Lean.mkConst ``Nat) ((List.range 96).map fun j =>
    mkRawNatLit (spread fun e =>
      cols[256 + 3 * laneData[e]!.2.2[j / 3]! + j % 3]!))

end MarkedTreeCut.FivePalette.Register.Tail
