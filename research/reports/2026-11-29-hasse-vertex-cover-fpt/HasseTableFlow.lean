import HasseWordFlow
import HasseSignedDivide
import HasseRecords

/-! Records and exact division in flows. The record routine runs on seven
stacks of the caller, named by a `Table`. A read pushes the indexed record onto
the caller's input-output stack, and a write overwrites the indexed record from
it. Wiring that stack to an operand or the output of the arithmetic unit moves
operands between a record table and the unit. Exact signed division runs on
the unit's `Wiring`. -/
namespace HasseCounting.Stack

namespace Routines

deriving instance Fintype for DivState
deriving instance Fintype for DivPhase

end Routines

namespace Records

deriving instance DecidableEq for Phase

instance : Fintype Phase :=
  Fintype.ofList [.next,.skip,.reset,.copy,.swap,.reset2,.rewind,.emit] fun x => by
    cases x <;> simp

end Records

namespace Arith
open Routines Records

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Exact division -/

/-- Divide the left operand word exactly by the right one into the output word. -/
def divFlow (u : Wiring K) : Flow K := .call (divPass.onto u.map) (.signA false) fun _ => .nop

theorem divFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (x y q : ℤ) (hx : x = q * y)
    (hy : y ≠ 0) (xlo : -2^w ≤ x) (xhi : x < 2^w) (ylo : -2^w ≤ y) (yhi : y < 2^w) {s : Store K}
    (hl : s u.lhs = enc (w+1) x) (hr : s u.rhs = enc (w+1) y) (ho : s u.out = [])
    (hf : s u.factor = []) (hs : s u.saved = []) (ht : s u.result = []) (hq : s u.quo = []) :
    Runs (divFlow u) s (s[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc (w+1) q])
      (divCost w (decide (x < 0)) (decide (y < 0))) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) divPass s (div_trace w x y q hx hy xlo xhi ylo yhi)
  rw [u.embed_of h s hf hs ht hq,u.embed_of h s hf hs ht hq] at tr
  have e0 : s[u.lhs ↦ enc (w+1) x][u.rhs ↦ enc (w+1) y][u.out ↦ []] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

/-! ### The record routine on the caller's stacks -/

/-- Seven stacks of the caller that hold the registers of the record routine:
the table, the unary index, the unary width, three scratch stacks and the
input-output stack. -/
structure Table (K : Type) where
  tab : K
  idx : K
  wid : K
  cnt : K
  buf : K
  tmp : K
  io : K

/-- The stacks of a table wiring, in a fixed order. -/
def Table.list (v : Table K) : List K := [v.tab,v.idx,v.wid,v.cnt,v.buf,v.tmp,v.io]

/-- Where each register of the record routine lies. -/
def Table.map (v : Table K) : Rec → K
  | .tab => v.tab
  | .idx => v.idx
  | .wid => v.wid
  | .cnt => v.cnt
  | .buf => v.buf
  | .tmp => v.tmp
  | .io => v.io

/-- A table wiring on distinct stacks is a renaming. -/
def Table.rename (v : Table K) (h : v.list.Nodup) : Rename Rec K where
  map := v.map
  inv k := if k = v.tab then some .tab else if k = v.idx then some .idx else
    if k = v.wid then some .wid else if k = v.cnt then some .cnt else
    if k = v.buf then some .buf else if k = v.tmp then some .tmp else
    if k = v.io then some .io else none
  inv_map x := by
    have h' := h
    simp only [Table.list] at h'
    nodup_ne h'
    cases x <;> simp [*, Table.map]
  map_inv := by
    intro k x e
    split_ifs at e <;> cases e <;> simp_all [Table.map]

theorem Table.embed_recs (v : Table K) (h : v.list.Nodup) (S : Store K)
    (a b c d e f g : List Bool) :
    (v.rename h).embed S (recs a b c d e f g) =
      S[v.tab ↦ a][v.idx ↦ b][v.wid ↦ c][v.cnt ↦ d][v.buf ↦ e][v.tmp ↦ f][v.io ↦ g] := by
  have h' := h
  simp only [Table.list] at h'
  nodup_ne h'
  funext k
  simp only [Rename.embed,Table.rename]
  split_ifs <;> simp_all

/-- A store of the record routine placed by a table wiring, whose width and
scratch registers agree with the caller's stacks, is the caller's store with the
table, the index and the input-output stack replaced. -/
theorem Table.embed_of (v : Table K) (h : v.list.Nodup) (s : Store K)
    {a b c d e f g : List Bool} (hc : s v.wid = c) (hd : s v.cnt = d) (he : s v.buf = e)
    (hf : s v.tmp = f) :
    (v.rename h).embed s (recs a b c d e f g) = s[v.tab ↦ a][v.idx ↦ b][v.io ↦ g] := by
  have h' := h
  simp only [Table.list] at h'
  nodup_ne h'
  rw [v.embed_recs h]
  funext k
  chain_at k [v.tab,v.idx,v.wid,v.cnt,v.buf,v.tmp,v.io]

/-- Push record `i` onto the input-output stack, for the unary `i` on the index
stack, which is consumed. -/
def readFlow (v : Table K) : Flow K := .call ((recordOp false).onto v.map) .next fun _ => .nop

/-- Overwrite record `i` with the word on top of the input-output stack. -/
def writeFlow (v : Table K) : Flow K := .call ((recordOp true).onto v.map) .next fun _ => .nop

theorem readFlow_runs (v : Table K) (h : v.list.Nodup) (W : ℕ) (rs : List (List Bool))
    (hw : ∀ r ∈ rs, r.length = W) (i : ℕ) (hi : i < rs.length) {s : Store K}
    (ht : s v.tab = rs.flatten) (hx : s v.idx = unary i) (hW : s v.wid = unary W)
    (hc : s v.cnt = []) (hb : s v.buf = []) (hm : s v.tmp = []) :
    Runs (readFlow v) s (s[v.idx ↦ []][v.io ↦ rs[i] ++ s v.io]) (readCost i W) := by
  have h' := h
  simp only [Table.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (v.rename h) (recordOp false) s
    (read_trace W rs hw i hi (s v.io))
  rw [v.embed_of h s hW hc hb hm,v.embed_of h s hW hc hb hm] at tr
  have e0 : s[v.tab ↦ rs.flatten][v.idx ↦ unary i][v.io ↦ s v.io] = s := by
    funext k
    chain_at k [v.tab,v.idx,v.io]
  have e1 : s[v.tab ↦ rs.flatten][v.idx ↦ []][v.io ↦ rs[i] ++ s v.io] =
      s[v.idx ↦ []][v.io ↦ rs[i] ++ s v.io] := by
    funext k
    chain_at k [v.tab,v.idx,v.io]
  rw [e0,e1] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

theorem writeFlow_runs (v : Table K) (h : v.list.Nodup) (W : ℕ) (rs : List (List Bool))
    (hw : ∀ r ∈ rs, r.length = W) (i : ℕ) (hi : i < rs.length) (new o : List Bool)
    (hn : new.length = W) {s : Store K} (ht : s v.tab = rs.flatten) (hx : s v.idx = unary i)
    (hW : s v.wid = unary W) (hc : s v.cnt = []) (hb : s v.buf = []) (hm : s v.tmp = [])
    (hio : s v.io = new ++ o) :
    Runs (writeFlow v) s (s[v.tab ↦ (rs.set i new).flatten][v.idx ↦ []][v.io ↦ o])
      (writeCost i W) := by
  have h' := h
  simp only [Table.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (v.rename h) (recordOp true) s
    (write_trace W rs hw i hi new o hn)
  rw [v.embed_of h s hW hc hb hm,v.embed_of h s hW hc hb hm] at tr
  have e0 : s[v.tab ↦ rs.flatten][v.idx ↦ unary i][v.io ↦ new ++ o] = s := by
    funext k
    chain_at k [v.tab,v.idx,v.io]
  rw [e0] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

end Arith

end HasseCounting.Stack
