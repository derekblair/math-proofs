import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Order 44: the charts (`two-degree-four/N42-N44-PROOF.md`)

Every chart is rooted at a W-root `x` with unique parents in layers two and three and no edge
inside layers one and two, so its layers `0` to `3` form the same rooted tree:

* `0` is the root `x`, and `1, 2, 3` are its neighbours;
* `4, 5` are the children of `1`, `6, 7` those of `2` and `8, 9` those of `3`;
* `10, 11` are the children of `4`, `12, 13` of `5`, `14, 15` of `6`, `16, 17` of `7`,
  `18, 19` of `8` and `20, 21` of `9`.

The vertices `0, …, 21` are closed: their neighbourhoods are the chart's. A chart adds the edges
inside layer three and the rim (layer four), labelled `22, …, 43` by parent slots in the order of
the parents. Each chart refutes its rows (the placements of the two hubs) in
`TwoDegreeFour44.Chart*.All`:

* chart A (case (a), no hub at distance three from `x`): the edge `10 14`; both hubs on the rim;
* charts B1h and B1s (case (b), one hub at distance three): the hub `18`, the edge `14 18` and one
  vertex of layer four with two parents, `37` below `18` and `20` (B1h) or `39` below `19` and `20`
  (B1s); the other hub on the rim below `1`;
* charts B2s and B2c (case (b), both hubs at distance three): the hubs `18` and `19` (B2s) or `18`
  and `20` (B2c), with the edges `10 18` and `14 19` (B2s) or `14 20` (B2c).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44

/-- The closed vertices of every chart: layers `0` to `3`. -/
def cl : List ℕ := List.range 22

/-- The layer of a label: its distance from the root `0`. -/
def chartLayer (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i < 4 then 1 else if i < 10 then 2 else if i < 22 then 3 else 4

/-- The edges of the rooted tree of layers `0` to `3`. -/
def tree : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9),
   (4, 10), (4, 11), (5, 12), (5, 13), (6, 14), (6, 15), (7, 16), (7, 17), (8, 18), (8, 19),
   (9, 20), (9, 21)]

namespace ChartA

/-- Chart A: the edge `10 14` inside layer three; rim `22` below `10`, `23, 24` below `11`, …,
`29` below `14`, `30, 31` below `15`, …, `42, 43` below `21`. -/
def E : List (ℕ × ℕ) :=
  tree ++ [(10, 14),
   (10, 22), (11, 23), (11, 24), (12, 25), (12, 26), (13, 27), (13, 28), (14, 29), (15, 30),
   (15, 31), (16, 32), (16, 33), (17, 34), (17, 35), (18, 36), (18, 37), (19, 38), (19, 39),
   (20, 40), (20, 41), (21, 42), (21, 43)]

end ChartA

namespace ChartB1h

/-- Chart B1h: the hub `18` with the edge `14 18`; the fold `37` below `18` and `20`. -/
def E : List (ℕ × ℕ) :=
  tree ++ [(14, 18),
   (10, 22), (10, 23), (11, 24), (11, 25), (12, 26), (12, 27), (13, 28), (13, 29), (14, 30),
   (15, 31), (15, 32), (16, 33), (16, 34), (17, 35), (17, 36), (18, 37), (18, 38), (19, 39),
   (19, 40), (20, 37), (20, 41), (21, 42), (21, 43)]

end ChartB1h

namespace ChartB1s

/-- Chart B1s: the hub `18` with the edge `14 18`; the fold `39` below `19` and `20`. -/
def E : List (ℕ × ℕ) :=
  tree ++ [(14, 18),
   (10, 22), (10, 23), (11, 24), (11, 25), (12, 26), (12, 27), (13, 28), (13, 29), (14, 30),
   (15, 31), (15, 32), (16, 33), (16, 34), (17, 35), (17, 36), (18, 37), (18, 38), (19, 39),
   (19, 40), (20, 39), (20, 41), (21, 42), (21, 43)]

end ChartB1s

namespace ChartB2s

/-- Chart B2s: the sibling hubs `18, 19` with the edges `10 18` and `14 19`. -/
def E : List (ℕ × ℕ) :=
  tree ++ [(10, 18), (14, 19),
   (10, 22), (11, 23), (11, 24), (12, 25), (12, 26), (13, 27), (13, 28), (14, 29), (15, 30),
   (15, 31), (16, 32), (16, 33), (17, 34), (17, 35), (18, 36), (18, 37), (19, 38), (19, 39),
   (20, 40), (20, 41), (21, 42), (21, 43)]

end ChartB2s

namespace ChartB2c

/-- Chart B2c: the cousin hubs `18, 20` with the edges `10 18` and `14 20`. -/
def E : List (ℕ × ℕ) :=
  tree ++ [(10, 18), (14, 20),
   (10, 22), (11, 23), (11, 24), (12, 25), (12, 26), (13, 27), (13, 28), (14, 29), (15, 30),
   (15, 31), (16, 32), (16, 33), (17, 34), (17, 35), (18, 36), (18, 37), (19, 38), (19, 39),
   (20, 40), (20, 41), (21, 42), (21, 43)]

end ChartB2c

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44
