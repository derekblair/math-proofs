import Std.Tactic.BVDecide

namespace AdjacentMonoTokens

abbrev Color := BitVec 2

def L (x : Color) : Color := ((x &&& 1) <<< 1) ||| (x >>> 1)
def tau (x : Color) : Color := x ^^^ (x >>> 1)
def R (x : Color) : Color := tau (L x)

def first (f u v : Color) := L (L f ^^^ R u) ^^^ R v
def second (f u v : Color) := R (L (tau f) ^^^ R u) ^^^ L v

def colors : List Color := [0,1,2,3]

theorem two_maps_identity :
  colors.all (fun f => colors.all (fun u => colors.all (fun v =>
      (first f u v == (f ^^^ first 0 u v)) &&
      (second f u v == (f ^^^ second 0 u v))))) = true := by native_decide

theorem token_delta :
  colors.all (fun f => ([0,1] : List Color).all (fun u =>
    ([0,1] : List Color).all (fun v => (first f u v ^^^ second f u v) == (u ^^^ v)))) = true :=
  by native_decide

theorem tau_swaps_fork_palettes :
  colors.all (fun f => colors.all (fun q => tau (L f ^^^ R q) == (R f ^^^ L q))) = true :=
  by native_decide

def paletteMaps : List (Color → Color) :=
  [fun x => L (L x),fun x => L (R x), fun x => R (L x), fun x => R (R x)]

def sixPaletteCodes : List Nat :=
  (paletteMaps.flatMap (fun P => [P, fun x => P (tau x)])).map
    (fun f => (f 1).toNat*16 + (f 2).toNat*4 + (f 3).toNat) |>.eraseDups.mergeSort

theorem two_reserved_forks_all_linear_parts : sixPaletteCodes = [27,30,39,45,54,57] :=
  by native_decide

def one (p : Color) : List Color := [L p,R p]
def natset (xs : List Color) := (xs.map BitVec.toNat).eraseDups.mergeSort
theorem gap_1 : natset (one 1) = [2,3] := by native_decide
theorem gap_2 : natset ((one 1).flatMap one) = [1,2,3] := by native_decide
theorem images_stay_complete : natset (([1,2,3] : List Color).flatMap one) = [1,2,3] := by native_decide

def fns : List Nat := [1,2,3]
def dot (a b : Nat) : Bool :=
  (List.range 2).foldl (fun s i => s != (a.testBit i && b.testBit i)) false
def card (q : Nat) := ((List.range 4).filter q.testBit).length
def spans (q : Nat) := fns.all (fun a => (List.range 4).any (fun x => q.testBit x && dot a x))
def affSpans (q : Nat) := spans q && fns.all
  (fun a => (List.range 4).any (fun x => q.testBit x && !dot a x))

theorem projection_sizes :
    (List.range 16).all (fun q => (!spans q || 2 <= card q) &&
        (!affSpans q || 3 <= card q)) = true := by native_decide

def intersectsShifted (q r t : Nat) : Bool :=
  (List.range 4).any (fun x => q.testBit x && r.testBit (x ^^^ t))

theorem projection_contact :
    (List.range 16).all (fun q => (List.range 16).all (fun r =>
      !(3 <= card q && 2 <= card r) ||
       (List.range 4).all (intersectsShifted q r))) = true := by native_decide

end AdjacentMonoTokens
