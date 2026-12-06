module

public import K4D9U6.Check

/-!
K4D9U6.CtxT — `mkCtx` with its two expensive tables passed in, so `mkCtx … = ctxLit` can be checked in pieces
(K4D9U6 copy by nu3/mknu.py; native, Neon review pending): ptab row by row, upTab once, then mkCtxT on the literal tables.
`mkCtx_eq` and `ptab_eq` hold by `rfl` (same definitions).
-/

@[expose] public section
namespace K4D9U6
open K4D9C6

def mkCtxT (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (pt : List (List (List Bool)))
    (up : List (List (List Nat))) : Ctx :=
  let pj := fun a b j => get3 pt a b j
  let badUp := fun u v k s => k ≥ 1 && getN3 up u v k ≥ s + 1
  let maskOf := fun (p : Nat → Bool) => (List.range q).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0
  { q := q, cq := cq, F := F, m := m,
    degQ := (List.range q).map fun a => ((List.range q).filter fun b => adjQ cq a b).length,
    r1forb := (List.range q).map fun a => (List.range q).map fun b =>
      (List.range 36).foldl (fun acc uv =>
        let u := uv / 6; let v := uv % 6
        if (List.range 8).any (fun j => j != 0 && pj a b j && (u != v || j == 7) && badUp v u (8 - j) j)
        then acc + 2 ^ uv else acc) 0,
    r2bad := (List.range 6).map fun u => (List.range q).map fun b => (List.range 6).map fun v =>
      maskOf fun a => (List.range 7).any fun j => j != 0 && pj a b j && (u != v || j == 6) && badUp v u (7 - j) (j + 1),
    h7 := (List.range q).map fun a => maskOf fun b => a != b && pj a b 7,
    conf := (List.range 6).map fun u => (List.range 6).map fun v => (List.range q).map fun a =>
      maskOf fun b => (List.range 6).any fun j => j != 0 && pj a b j && (u != v || j == 5) && badUp v u (6 - j) (j + 2) }

theorem mkCtx_eq (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) :
    mkCtx q cq F m = mkCtxT q cq F m (ptab q cq) (upTab F m) := rfl

def prow (q : Nat) (cq : List (Nat × Nat)) (a : Nat) : List (List Bool) :=
  (List.range q).map fun b => (List.range 8).map fun j => pjRaw q cq a b j

theorem ptab_eq (q : Nat) (cq : List (Nat × Nat)) : ptab q cq = (List.range q).map (prow q cq) := rfl

end K4D9U6
end
