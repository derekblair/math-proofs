module

public import K4D9U6.Check

/-! K4D9U6.UpRows — `upTab` row by row (memory-cap split of b16 `hup` proofs, k4d9/lean_probe/uprows.py; native, Neon review
pending). -/

@[expose] public section
namespace K4D9C6

def rowF (es : List (Nat × Nat × Nat × Nat)) (u : Nat) : List (List Nat) :=
  (List.range 6).map fun v => (List.range 9).map fun k =>
    es.foldl (fun acc e => if e.1 == u && e.2.1 == v && e.2.2.1 == k then max acc e.2.2.2 else acc) 0

theorem upTab_rows (F : List (Nat × Nat)) (m : List Nat) :
    upTab F m = [rowF (upEntries F m) 0, rowF (upEntries F m) 1, rowF (upEntries F m) 2, rowF (upEntries F m) 3,
      rowF (upEntries F m) 4, rowF (upEntries F m) 5] := rfl

end K4D9C6
end
