import Std

namespace FourTerminal
structure Row where
  flux : UInt64
  cuts : UInt64
deriving Inhabited

def hexDigit (c : Char) : Option Nat :=
  if c ≥ '0' && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if c ≥ 'a' && c ≤ 'f' then some (c.toNat - 'a'.toNat+10)
  else none

def parse (s : String) : Option Row := do
  let [f,g] := (s.splitOn " ").filter (!·.isEmpty) | none
  let n ← f.toList.foldlM (fun x c => (hexDigit c).map (fun t => 16*x+t)) 0
  let ds ← g.toList.mapM hexDigit
  if f.isEmpty || n ≥ 2^64 || ds.length != 16 || !(ds.all (· ≤ 4)) then none else
    return ⟨n.toUInt64,(ds.zipIdx.foldl (fun a (d,i) => a ||| (d.toUInt64 <<< (3*i).toUInt64)) 0)⟩

def table :=
  ((include_str "four_mark_16digits.txt").splitOn "\n").filter (!·.isEmpty) |>.toArray.mapM parse

def perms : List (Array Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun c => (List.range 4).filterMap fun d =>
      if a != b && a != c && a != d && b != c && b != d && c != d then some #[a,b,c,d] else none

def tupleOf (f : Fin 4 → Fin 4) : Array Nat :=
  #[(f 0).val,(f 1).val,(f 2).val,(f 3).val]

theorem perms_cover (f : Fin 4 → Fin 4)
    (inj : ∀ ⦃i j⦄, f i = f j → i = j) : tupleOf f ∈ perms := by
  have d (i j : Fin 4) (h : i ≠ j) : (f i).val ≠ (f j).val :=
    fun e => h (inj (Fin.eq_of_val_eq e))
  simp only [perms, List.mem_flatMap, List.mem_range]
  refine ⟨(f 0).val,(f 0).isLt,(f 1).val,(f 1).isLt,(f 2).val,(f 2).isLt,?_⟩
  exact List.mem_filterMap.mpr ⟨(f 3).val,List.mem_range.mpr (f 3).isLt,by
    simp [tupleOf,d 0 1 (by decide),d 0 2 (by decide),d 0 3 (by decide),
      d 1 2 (by decide),d 1 3 (by decide),d 2 3 (by decide)]⟩

def transportMask (p : Array Nat) (m : Nat) : Nat :=
  (List.range 4).foldl (fun n i => if m.testBit i then n ||| (1 <<< p[i]!) else n) 0

def point (p : Array Nat) (x : Nat) : Nat := Id.run do
  let a := x%4; let b := x/4%4; let c := x/16%4
  let y := #[a,b,c,1 ^^^ a ^^^ b ^^^ c]
  let mut z := #[0,0,0,0]
  for i in [0:4] do z := z.set! p[i]! y[i]!
  return z[0]!+4*z[1]!+16*z[2]!

def digit (c : UInt64) (m : Nat) : UInt64 := (c >>> (3*m).toUInt64) &&& 7

def move (p : Array Nat) (r : Row) : Row := Id.run do
  let mut f : UInt64 := 0
  let mut c : UInt64 := 0
  for i in [0:64] do
    if (r.flux >>> i.toUInt64) &&& 1 == 1 then
      f := f ||| (1 <<< (point p i).toUInt64)
  for i in [0:16] do
    c := c ||| (digit r.cuts i <<< (3*transportMask p i).toUInt64)
  return ⟨f,c⟩

def threshold (i m : Nat) : Nat :=
  if ((List.range 4).any fun j => j != i && (m == 2^j || m == 15-2^j)) then 3 else 4

def required (i m : Nat) (x y : Row) : Prop :=
  threshold i m ≤ (digit x.cuts m).toNat + (digit y.cuts m).toNat

instance (i m : Nat) (x y : Row) : Decidable (required i m x y) :=
  inferInstanceAs (Decidable (threshold i m ≤ (digit x.cuts m).toNat + (digit y.cuts m).toNat))

def cutCompatible (x y : Row) : Bool :=
  (List.range 4).any fun i =>
    (List.range 14).all fun k => decide (required i (k+1) x y)

theorem cutCompatible_spec {x y : Row} :
    cutCompatible x y = true ↔
    ∃ i < 4, ∀ m, 1 ≤ m → m < 15 → required i m x y := by
  simp only [cutCompatible, List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨i,hi,?_⟩
    intro m hlo hhi
    have a := h (m-1) (by omega)
    simpa [show m-1+1=m by omega] using a
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,fun k hk => h (k+1) (by omega) (by omega)⟩

def safePair (x y : Row) : Bool :=
  (x.flux &&& y.flux) != 0 || !cutCompatible x y

def safe (rs : Array Row) : Bool :=
  perms.all fun p =>
    let ts := rs.map (move p)
    rs.all fun x => ts.all (safePair x)

theorem terminal_sound {rs : Array Row} (pass : safe rs = true)
    {p : Array Nat} (hp : p ∈ perms) {x y : Row} (hx : x ∈ rs) (hy : y ∈ rs)
    (hcut : cutCompatible x (move p y) = true) :
    (x.flux &&& (move p y).flux) ≠ 0 := by
  have a := List.all_eq_true.mp pass _ hp
  have b := Array.all_eq_true_iff_forall_mem.mp a _ hx
  have c := Array.all_eq_true_iff_forall_mem.mp b (move p y) (Array.mem_map_of_mem hy)
  simpa [safePair,hcut] using c

def fullCheck :=
  match table with
  | some rs => rs.size == 2871 && safe rs
  | none => false

#print axioms terminal_sound
end FourTerminal
