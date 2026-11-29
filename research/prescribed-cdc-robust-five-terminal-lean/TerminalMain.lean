import TerminalSound
namespace TripodTerminal

structure Row where
  f : Flux
  s : Sig
deriving Inhabited

def hex (s : String) : Option Nat := do
  if s.isEmpty then none else
  s.toList.foldlM (fun a c =>
    let n := c.toNat
    if 48 ≤ n && n ≤ 57 then some (16*a+n-48)
    else if 97 ≤ n && n ≤ 102 then some (16*a+n-87) else none) 0

def pack (a : Array UInt8) : Sig := Id.run do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 0
  for i in [0:16] do
    if i < 12 then lo := lo ||| (a[i]!.toUInt64 <<< (5*i).toUInt64)
    else hi := hi ||| (a[i]!.toUInt64 <<< (5*(i-12)).toUInt64)
  return ⟨lo,hi⟩

def parse (line : String) : Option Row := do
  let a ← (line.splitOn " ").filter (!·.isEmpty) |>.mapM hex
  let a := a.toArray
  if a.size != 20 || !(a.extract 0 4).all (· < 2^64) ||
      !(a.extract 4 20).all (· < 18) then none else
  return ⟨⟨a[0]!.toUInt64,a[1]!.toUInt64,a[2]!.toUInt64,a[3]!.toUInt64⟩,
    pack ((a.extract 4 20).map Nat.toUInt8)⟩

def perms : Array (Array Nat) := Id.run do
  let mut out := #[]
  for a in [0:5] do
    for b in [0:5] do
      for c in [0:5] do
        for d in [0:5] do
          for e in [0:5] do
            if a != b && a != c && a != d && a != e && b != c && b != d && b != e &&
              c != d && c != e && d != e then out := out.push #[a,b,c,d,e]
  return out

def perm (p : Array Nat) (m : Nat) : Nat :=
  (List.range 5).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< p[i]!) else acc) 0

def odd (m : Nat) : Bool := (List.range 4).foldl (fun b i => xor b (m.testBit i)) false

def swaps : Array UInt8 := #[0,1,3,2,4,6,5,7,9,8,10,12,11,13,14,15,16,17]

def permSig (p : Array Nat) (a : Sig) : Sig := Id.run do
  let mut r := Array.replicate 16 (0 : UInt8)
  for i in [0:16] do
    let k := p[i]!
    if k < 16 then r := r.set! k (a.get i)
    else r := r.set! (31-k) swaps[(a.get i).toNat]!
  return pack r

structure Move where
  ps : Array Nat
  pm : Array Nat
  table : ByteArray
  tableH : ByteArray

def mkMove (p : Array Nat) : Move := Id.run do
  let pm := (Array.range 16).map (perm p)
  let ps := (Array.range 16).map (fun i => (perm p (if odd i then i+16 else i))%16)
  let vs := (Array.range 16).map (fun i => (perm p (if odd i then i else i+16))%16)
  let mut a : Array UInt16 := #[0]
  let mut lo := ByteArray.emptyWithCapacity 65536
  let mut hi := ByteArray.emptyWithCapacity 65536
  lo := lo.push 0
  hi := hi.push 0
  for i in [1:65536] do
    let l := i &&& (i-1)
    let q := (i-l).log2
    let z := a[l]! ||| ((1 : UInt16) <<< vs[q]!.toUInt16)
    a := a.push z
    lo := lo.push z.toUInt8
    hi := hi.push ((z >>> 8).toUInt8)
  return ⟨ps,pm,lo,hi⟩

def Move.flux (m : Move) (f : Flux) : Flux := Id.run do
  let a := #[f.a,f.b,f.c,f.d]
  let mut r : Array UInt64 := #[0,0,0,0]
  for i in [0:16] do
    let x := ((a[i/4]! >>> (16*(i%4)).toUInt64) &&& 65535).toNat
    let y := m.table[x]!.toUInt64 ||| (m.tableH[x]!.toUInt64 <<< 8)
    let q := m.ps[i]!
    r := r.modify (q/4) (fun z => z ||| (y <<< (16*(q%4)).toUInt64))
  return ⟨r[0]!,r[1]!,r[2]!,r[3]!⟩

abbrev Buckets := Std.HashMap Sig (Array Flux)

def addRow (m : Buckets) (r : Row) : Buckets :=
  m.alter r.s (fun a => some ((a.getD #[]).push r.f))

def HasRow (m : Buckets) (r : Row) : Prop :=
  r.f ∈ m[r.s]?.getD #[]

theorem add_has (m : Buckets) (r : Row) : HasRow (addRow m r) r := by
  simp [HasRow, addRow]

theorem add_keeps {m : Buckets} {r : Row} (h : HasRow m r) (s : Row) :
    HasRow (addRow m s) r := by
  by_cases hh : s.s = r.s
  · rw [HasRow, addRow, Std.HashMap.getElem?_alter]
    simp [hh, Array.mem_push, HasRow] at *
    exact Or.inl h
  · simpa [HasRow, addRow, Std.HashMap.getElem?_alter, hh] using h

theorem fold_has {m : Buckets} {r : Row} (h : HasRow m r) (xs : List Row) :
    HasRow (xs.foldl addRow m) r := by
  induction xs generalizing m with
  | nil => exact h
  | cons a as ih => exact ih (add_keeps h a)

theorem fold_cover {r : Row} {xs : List Row} (h : r ∈ xs) (m : Buckets) :
    HasRow (xs.foldl addRow m) r := by
  induction xs generalizing m with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a
      exact fold_has (add_has m r) as
    · exact ih e (addRow m a)

def groups (rows : Array Row) : Array Group :=
  let m : Buckets := rows.toList.foldl addRow {}
  m.toArray.map (fun (s,fs) => mkGroup s fs)

theorem groups_cover {rows : Array Row} {r : Row} (hr : r ∈ rows) :
    ∃ g ∈ groups rows, g.s = r.s ∧ r.f ∈ g.fs := by
  let m : Buckets := rows.toList.foldl addRow {}
  have h : HasRow m r := fold_cover (show r ∈ rows.toList by simpa using hr) {}
  have ht : r.f ∈ m[r.s]?.getD #[] := h
  cases he : m[r.s]? with
  | none => simp [he] at ht
  | some fs =>
    have hp : (r.s,fs) ∈ m.toArray := Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr he
    exact ⟨mkGroup r.s fs, Array.mem_map_of_mem hp, rfl, by simpa [he] using ht⟩

def readRows (lines : Array String) : Option (Array Row) := do
  let rows ← lines.mapM parse
  if rows.size != 51807 then none else some rows

def rightGroups (rows : Array Row) (permIndex : Nat) : Array Group :=
  let move := mkMove perms[permIndex]!
  groups (rows.map (fun r => ⟨move.flux r.f, permSig move.pm r.s⟩))

def shard (lines : Array String) (start stop : Nat) : Bool :=
  match readRows lines with
  | none => false
  | some rows =>
    let left := groups rows
    (Array.range (min 120 stop - start)).all fun k => check left (rightGroups rows (start+k))

theorem shard_sound {lines : Array String} {rows : Array Row} {start stop k : Nat}
    (read : readRows lines = some rows) (pass : shard lines start stop = true)
    (kl : start ≤ k) (kr : k < min 120 stop)
    {x y : Row} (hx : x ∈ rows) (hy : y ∈ rows)
    (hh : let move := mkMove perms[k]!
          robust x.s (permSig move.pm y.s) = true)
    (hd : let move := mkMove perms[k]!
          disj x.f (move.flux y.f) = true) :
    good x.f ((mkMove perms[k]!).flux y.f) = true := by
  simp only [shard, read] at pass
  have hk : k-start ∈ Array.range (min 120 stop-start) := by
    rw [Array.mem_range]; omega
  have hc := Array.all_eq_true_iff_forall_mem.mp pass (k-start) hk
  rw [show start + (k-start) = k by omega] at hc
  let move := mkMove perms[k]!
  let y' : Row := ⟨move.flux y.f, permSig move.pm y.s⟩
  rcases groups_cover hx with ⟨a,ha,ea,exa⟩
  have hm : y' ∈ rows.map (fun r => (⟨move.flux r.f, permSig move.pm r.s⟩ : Row)) :=
    Array.mem_map_of_mem hy
  rcases groups_cover hm with ⟨b,hb,eb,exb⟩
  exact sound hc ha hb exa exb (by rw [ea,eb]; exact hh) hd

#print axioms shard_sound

def run (args : List String) : IO Unit := do
  let some path := args[0]? | throw (IO.userError "profile file required")
  let start := args[1]?.bind String.toNat? |>.getD 0
  let stop := args[2]?.bind String.toNat? |>.getD 120
  let ls ← IO.FS.lines (System.FilePath.mk path)
  let some rows := readRows ls | throw (IO.userError "malformed profile or unexpected row count")
  let left := groups rows
  IO.println s!"CANON rows {rows.size} envelopes {left.size}"
  for k in [start:min 120 stop] do
    let right := rightGroups rows k
    if !check left right then throw (IO.userError s!"FAIL perm {k}")
    IO.println s!"PASS perm {k} envelopes {right.size}"

end TripodTerminal

