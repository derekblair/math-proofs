"""Translate direct residual graph/point certificates into literal Lean data."""
from pathlib import Path
import json
J=json.loads(Path('ORBIT-TERMINALS.json').read_text())
mk=lambda a:"["+",".join(map(str,a))+"]"
T=["  ⟨"+mk(Q['left'])+","+mk(Q['right'])+','+
        str(sum(1<<(a*27+b)for a,b in Q['edges']))+"⟩" for Q in J]
Path('OrbitTileData.lean').write_text('''import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
namespace OrbitTile
structure TileCase where
 left : List Nat
 right : List Nat
 graph : Nat
def fixture : List TileCase := [
'''+',\n'.join(T)+']\nend OrbitTile\n')
