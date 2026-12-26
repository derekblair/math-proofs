import HasseEnumeration

/-! Each array is a graph of key-value pairs. The lookup operation
scans this graph, so a read does not repeat construction of the
entry. The size theorem also applies at the empty index type. -/
namespace HasseCounting.Exec

abbrev Table (U : Type) := Finset (U × ℚ)

variable {U : Type}

def freeze [Fintype U] (f : U → ℚ) : Table U :=
  Finset.univ.map ⟨fun i => (i, f i), fun _ _ h => congrArg Prod.fst h⟩

def read [DecidableEq U] (t : Table U) (i : U) : ℚ :=
  ∑ x ∈ t, if x.1 = i then x.2 else 0

theorem freeze_card [Fintype U] (f : U → ℚ) : (freeze f).card = Fintype.card U := by
  rw [freeze,Finset.card_map,Finset.card_univ]

@[simp] theorem read_freeze [DecidableEq U] [Fintype U] (f : U → ℚ) : read (freeze f) = f := by
  funext i
  rw [read,freeze,Finset.sum_map]
  change (∑ x, if x = i then f x else 0) = f i
  simp

end HasseCounting.Exec
