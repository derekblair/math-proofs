module

public import D6.CutsD6_s01
public import D6.CutsD6_s02
public import D6.CutsD6_s03
public import D6.CutsD6_s04
public import D6.CutsD6_s05
public import D6.CutsD6_s06
public import D6.CutsD6_s07
public import D6.CutsD6_s08
public import D6.CutsD6_s09
public import D6.CutsD6_s10
public import D6.CutsD6_s11
public import D6.CutsD6_s12
public import D6.CutsD6_s13
public import D6.CutsD6_s14
public import D6.CutsD6_s15
public import D6.CutsD6_s16
public import D6.CutsD6_s17
public import D6.CutsD6_s18
public import D6.CutsD6_s19
public import D6.CutsD6_s20
public import D6.CutsD6_s21
public import D6.CutsD6_s22
public import D6.CutsD6_s23
public import D6.CutsD6_s24
public import D6.CutsD6_s25
public import D6.CutsD6_s26
public import D6.CutsD6_s27
public import D6.CutsD6_s28
public import D6.CutsD6_s29
public import D6.CutsD6_s30
public import D6.CutsD6_s31
public import D6.CutsD6_s32
public import D6.CutsD6_s33
public import D6.CutsD6_s34
public import D6.CutsD6_s35
public import D6.CutsD6_s36

/-
# D6.LeavesD6_Data

Exact 392-leaf table (`leavesD6List`), length/nodup/DIMACS-validity proofs,
and pure-`Init` shallow-depth coverage theorems for `r0 = 6..12`.
-/

namespace D6

@[expose] public section

def leavesD6List : List LeafD6 :=
  leavesD6_s01 ++
  leavesD6_s02 ++
  leavesD6_s03 ++
  leavesD6_s04 ++
  leavesD6_s05 ++
  leavesD6_s06 ++
  leavesD6_s07 ++
  leavesD6_s08 ++
  leavesD6_s09 ++
  leavesD6_s10 ++
  leavesD6_s11 ++
  leavesD6_s12 ++
  leavesD6_s13 ++
  leavesD6_s14 ++
  leavesD6_s15 ++
  leavesD6_s16 ++
  leavesD6_s17 ++
  leavesD6_s18 ++
  leavesD6_s19 ++
  leavesD6_s20 ++
  leavesD6_s21 ++
  leavesD6_s22 ++
  leavesD6_s23 ++
  leavesD6_s24 ++
  leavesD6_s25 ++
  leavesD6_s26 ++
  leavesD6_s27 ++
  leavesD6_s28 ++
  leavesD6_s29 ++
  leavesD6_s30 ++
  leavesD6_s31 ++
  leavesD6_s32 ++
  leavesD6_s33 ++
  leavesD6_s34 ++
  leavesD6_s35 ++
  leavesD6_s36

def specsD6List : List (Nat × Nat × LeafModeD6) :=
  specsD6_s01 ++
  specsD6_s02 ++
  specsD6_s03 ++
  specsD6_s04 ++
  specsD6_s05 ++
  specsD6_s06 ++
  specsD6_s07 ++
  specsD6_s08 ++
  specsD6_s09 ++
  specsD6_s10 ++
  specsD6_s11 ++
  specsD6_s12 ++
  specsD6_s13 ++
  specsD6_s14 ++
  specsD6_s15 ++
  specsD6_s16 ++
  specsD6_s17 ++
  specsD6_s18 ++
  specsD6_s19 ++
  specsD6_s20 ++
  specsD6_s21 ++
  specsD6_s22 ++
  specsD6_s23 ++
  specsD6_s24 ++
  specsD6_s25 ++
  specsD6_s26 ++
  specsD6_s27 ++
  specsD6_s28 ++
  specsD6_s29 ++
  specsD6_s30 ++
  specsD6_s31 ++
  specsD6_s32 ++
  specsD6_s33 ++
  specsD6_s34 ++
  specsD6_s35 ++
  specsD6_s36

theorem leavesD6List_specs :
    leavesD6List.map (fun l => (l.n, l.r0, l.mode)) = specsD6List := by
  unfold leavesD6List specsD6List
  simp only [List.map_append,
    leavesD6_s01_specs,
    leavesD6_s02_specs,
    leavesD6_s03_specs,
    leavesD6_s04_specs,
    leavesD6_s05_specs,
    leavesD6_s06_specs,
    leavesD6_s07_specs,
    leavesD6_s08_specs,
    leavesD6_s09_specs,
    leavesD6_s10_specs,
    leavesD6_s11_specs,
    leavesD6_s12_specs,
    leavesD6_s13_specs,
    leavesD6_s14_specs,
    leavesD6_s15_specs,
    leavesD6_s16_specs,
    leavesD6_s17_specs,
    leavesD6_s18_specs,
    leavesD6_s19_specs,
    leavesD6_s20_specs,
    leavesD6_s21_specs,
    leavesD6_s22_specs,
    leavesD6_s23_specs,
    leavesD6_s24_specs,
    leavesD6_s25_specs,
    leavesD6_s26_specs,
    leavesD6_s27_specs,
    leavesD6_s28_specs,
    leavesD6_s29_specs,
    leavesD6_s30_specs,
    leavesD6_s31_specs,
    leavesD6_s32_specs,
    leavesD6_s33_specs,
    leavesD6_s34_specs,
    leavesD6_s35_specs,
    leavesD6_s36_specs
  ]

theorem leavesD6List_length : leavesD6List.length = 392 := by
  unfold leavesD6List
  simp only [List.length_append,
    leavesD6_s01_length,
    leavesD6_s02_length,
    leavesD6_s03_length,
    leavesD6_s04_length,
    leavesD6_s05_length,
    leavesD6_s06_length,
    leavesD6_s07_length,
    leavesD6_s08_length,
    leavesD6_s09_length,
    leavesD6_s10_length,
    leavesD6_s11_length,
    leavesD6_s12_length,
    leavesD6_s13_length,
    leavesD6_s14_length,
    leavesD6_s15_length,
    leavesD6_s16_length,
    leavesD6_s17_length,
    leavesD6_s18_length,
    leavesD6_s19_length,
    leavesD6_s20_length,
    leavesD6_s21_length,
    leavesD6_s22_length,
    leavesD6_s23_length,
    leavesD6_s24_length,
    leavesD6_s25_length,
    leavesD6_s26_length,
    leavesD6_s27_length,
    leavesD6_s28_length,
    leavesD6_s29_length,
    leavesD6_s30_length,
    leavesD6_s31_length,
    leavesD6_s32_length,
    leavesD6_s33_length,
    leavesD6_s34_length,
    leavesD6_s35_length,
    leavesD6_s36_length
  ]

private theorem mem_append_valid {a b : List LeafD6}
    (ha : ∀ x ∈ a, ValidLeafParamsD6 6 21 x)
    (hb : ∀ x ∈ b, ValidLeafParamsD6 6 21 x) :
    ∀ x ∈ a ++ b, ValidLeafParamsD6 6 21 x := fun x hx =>
  (List.mem_append.mp hx).elim (ha x) (hb x)

theorem leavesD6List_valid_params :
    ∀ leaf ∈ leavesD6List, ValidLeafParamsD6 6 21 leaf :=
  mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (mem_append_valid (leavesD6_s01_valid) leavesD6_s02_valid) leavesD6_s03_valid) leavesD6_s04_valid) leavesD6_s05_valid) leavesD6_s06_valid) leavesD6_s07_valid) leavesD6_s08_valid) leavesD6_s09_valid) leavesD6_s10_valid) leavesD6_s11_valid) leavesD6_s12_valid) leavesD6_s13_valid) leavesD6_s14_valid) leavesD6_s15_valid) leavesD6_s16_valid) leavesD6_s17_valid) leavesD6_s18_valid) leavesD6_s19_valid) leavesD6_s20_valid) leavesD6_s21_valid) leavesD6_s22_valid) leavesD6_s23_valid) leavesD6_s24_valid) leavesD6_s25_valid) leavesD6_s26_valid) leavesD6_s27_valid) leavesD6_s28_valid) leavesD6_s29_valid) leavesD6_s30_valid) leavesD6_s31_valid) leavesD6_s32_valid) leavesD6_s33_valid) leavesD6_s34_valid) leavesD6_s35_valid) leavesD6_s36_valid

theorem cnfD6List_valid :
    ∀ leaf ∈ leavesD6List, ValidCNF (cnfD6NumVars leaf) (cnfD6 leaf) :=
  fun _ hl => cnfD6_valid (leavesD6List_valid_params _ hl)

private def keyBuckets : List (List (List Nat)) := [
  specsD6_s01.map specKey,
  specsD6_s02.map specKey,
  specsD6_s03.map specKey,
  specsD6_s04.map specKey,
  specsD6_s05.map specKey,
  specsD6_s06.map specKey,
  specsD6_s07.map specKey,
  specsD6_s08.map specKey,
  specsD6_s09.map specKey,
  specsD6_s10.map specKey,
  specsD6_s11.map specKey,
  specsD6_s12.map specKey,
  specsD6_s13.map specKey,
  specsD6_s14.map specKey,
  specsD6_s15.map specKey,
  specsD6_s16.map specKey,
  specsD6_s17.map specKey,
  specsD6_s18.map specKey,
  specsD6_s19.map specKey,
  specsD6_s20.map specKey,
  specsD6_s21.map specKey,
  specsD6_s22.map specKey,
  specsD6_s23.map specKey,
  specsD6_s24.map specKey,
  specsD6_s25.map specKey,
  specsD6_s26.map specKey,
  specsD6_s27.map specKey,
  specsD6_s28.map specKey,
  specsD6_s29.map specKey,
  specsD6_s30.map specKey,
  specsD6_s31.map specKey,
  specsD6_s32.map specKey,
  specsD6_s33.map specKey,
  specsD6_s34.map specKey,
  specsD6_s35.map specKey,
  specsD6_s36.map specKey
]

private theorem keyBuckets_flatten_eq :
    keyBuckets.flatten = specsD6List.map specKey := by
  unfold keyBuckets specsD6List
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.append_assoc]

private theorem keyBuckets_adj_sorted :
    strictlySortedAdj natListLt keyBuckets = true := by decide

theorem specsD6List_nodup : specsD6List.Nodup := by
  have hmem : ∀ xs ∈ keyBuckets, xs ≠ [] ∧ strictlySortedBy natListLt xs = true := by
    intro xs hxs
    simp only [keyBuckets, List.mem_cons, List.not_mem_nil, or_false] at hxs
    rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨specsD6_s01_keys_ne, specsD6_s01_sorted⟩
    · exact ⟨specsD6_s02_keys_ne, specsD6_s02_sorted⟩
    · exact ⟨specsD6_s03_keys_ne, specsD6_s03_sorted⟩
    · exact ⟨specsD6_s04_keys_ne, specsD6_s04_sorted⟩
    · exact ⟨specsD6_s05_keys_ne, specsD6_s05_sorted⟩
    · exact ⟨specsD6_s06_keys_ne, specsD6_s06_sorted⟩
    · exact ⟨specsD6_s07_keys_ne, specsD6_s07_sorted⟩
    · exact ⟨specsD6_s08_keys_ne, specsD6_s08_sorted⟩
    · exact ⟨specsD6_s09_keys_ne, specsD6_s09_sorted⟩
    · exact ⟨specsD6_s10_keys_ne, specsD6_s10_sorted⟩
    · exact ⟨specsD6_s11_keys_ne, specsD6_s11_sorted⟩
    · exact ⟨specsD6_s12_keys_ne, specsD6_s12_sorted⟩
    · exact ⟨specsD6_s13_keys_ne, specsD6_s13_sorted⟩
    · exact ⟨specsD6_s14_keys_ne, specsD6_s14_sorted⟩
    · exact ⟨specsD6_s15_keys_ne, specsD6_s15_sorted⟩
    · exact ⟨specsD6_s16_keys_ne, specsD6_s16_sorted⟩
    · exact ⟨specsD6_s17_keys_ne, specsD6_s17_sorted⟩
    · exact ⟨specsD6_s18_keys_ne, specsD6_s18_sorted⟩
    · exact ⟨specsD6_s19_keys_ne, specsD6_s19_sorted⟩
    · exact ⟨specsD6_s20_keys_ne, specsD6_s20_sorted⟩
    · exact ⟨specsD6_s21_keys_ne, specsD6_s21_sorted⟩
    · exact ⟨specsD6_s22_keys_ne, specsD6_s22_sorted⟩
    · exact ⟨specsD6_s23_keys_ne, specsD6_s23_sorted⟩
    · exact ⟨specsD6_s24_keys_ne, specsD6_s24_sorted⟩
    · exact ⟨specsD6_s25_keys_ne, specsD6_s25_sorted⟩
    · exact ⟨specsD6_s26_keys_ne, specsD6_s26_sorted⟩
    · exact ⟨specsD6_s27_keys_ne, specsD6_s27_sorted⟩
    · exact ⟨specsD6_s28_keys_ne, specsD6_s28_sorted⟩
    · exact ⟨specsD6_s29_keys_ne, specsD6_s29_sorted⟩
    · exact ⟨specsD6_s30_keys_ne, specsD6_s30_sorted⟩
    · exact ⟨specsD6_s31_keys_ne, specsD6_s31_sorted⟩
    · exact ⟨specsD6_s32_keys_ne, specsD6_s32_sorted⟩
    · exact ⟨specsD6_s33_keys_ne, specsD6_s33_sorted⟩
    · exact ⟨specsD6_s34_keys_ne, specsD6_s34_sorted⟩
    · exact ⟨specsD6_s35_keys_ne, specsD6_s35_sorted⟩
    · exact ⟨specsD6_s36_keys_ne, specsD6_s36_sorted⟩
  have hflat : strictlySortedBy natListLt keyBuckets.flatten = true :=
    strictlySortedBy_flatten keyBuckets hmem keyBuckets_adj_sorted
  rw [keyBuckets_flatten_eq] at hflat
  have hkeys_nd : (specsD6List.map specKey).Nodup :=
    strictlySortedBy_nodup natListLt_irrefl natListLt_trans hflat
  exact list_nodup_of_map specKey hkeys_nd

theorem leavesD6Id_nodup : (leavesD6List.map leafIdD6).Nodup := by
  have hid_eq : leavesD6List.map leafIdD6 = specsD6List.map specId := by
    rw [← leavesD6List_specs, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [hid_eq]
  exact list_nodup_of_map_inj specId (fun _ _ => specId_inj) specsD6List_nodup

theorem leavesD6List_nodup : leavesD6List.Nodup :=
  list_nodup_of_map leafIdD6 leavesD6Id_nodup

theorem spec_mem_leavesD6List {n r0 : Nat} {mode : LeafModeD6}
    (h : (n, r0, mode) ∈ specsD6List) :
    ∃ leaf ∈ leavesD6List, leaf.n = n ∧ leaf.r0 = r0 ∧ leaf.mode = mode := by
  rw [← leavesD6List_specs, List.mem_map] at h
  rcases h with ⟨leaf, hl, heq⟩
  injection heq with hn hr
  injection hr with hr0 hm
  exact ⟨leaf, hl, hn, hr0, hm⟩

private theorem mem_append_left_right {α : Type} {a b : List α} {x : α}
    (h : x ∈ a ∨ x ∈ b) : x ∈ a ++ b := List.mem_append.mpr h

private theorem mem_s01_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s01) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))))))

private theorem mem_s02_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s02) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))))))

private theorem mem_s03_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s03) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))))))

private theorem mem_s04_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s04) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))))

private theorem mem_s05_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s05) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))))

private theorem mem_s06_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s06) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))

private theorem mem_s07_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s07) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))

private theorem mem_s08_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s08) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))

private theorem mem_s09_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s09) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))

private theorem mem_s10_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s10) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))

private theorem mem_s11_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s11) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))

private theorem mem_s12_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s12) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))

private theorem mem_s13_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s13) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private theorem mem_s14_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s14) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private theorem mem_s15_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s15) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private theorem mem_s16_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s16) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private theorem mem_s17_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s17) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private theorem mem_s18_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s18) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private theorem mem_s19_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s19) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private theorem mem_s20_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s20) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private theorem mem_s21_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s21) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private theorem mem_s22_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s22) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private theorem mem_s23_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s23) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private theorem mem_s24_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s24) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private theorem mem_s25_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s25) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private theorem mem_s26_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s26) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private theorem mem_s27_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s27) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))

private theorem mem_s28_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s28) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))

private theorem mem_s29_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s29) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))

private theorem mem_s30_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s30) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))

private theorem mem_s31_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s31) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))

private theorem mem_s32_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s32) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

private theorem mem_s33_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s33) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem mem_s34_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s34) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

private theorem mem_s35_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s35) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inl (Or.inr h)

private theorem mem_s36_specs {s : Nat × Nat × LeafModeD6} (h : s ∈ specsD6_s36) : s ∈ specsD6List := by
  unfold specsD6List
  simp only [List.mem_append]
  exact Or.inr h

def shardBucketByN : Nat → List (List (Nat × Nat × LeafModeD6))
  | 7 => [specsD6_s01]
  | 8 => [specsD6_s01]
  | 9 => [specsD6_s01]
  | 10 => [specsD6_s01, specsD6_s02]
  | 11 => [specsD6_s02, specsD6_s03, specsD6_s04]
  | 12 => [specsD6_s04, specsD6_s05, specsD6_s06]
  | 13 => [specsD6_s07, specsD6_s08, specsD6_s09, specsD6_s10, specsD6_s11]
  | 14 => [specsD6_s12, specsD6_s13, specsD6_s14, specsD6_s15, specsD6_s16]
  | 15 => [specsD6_s17, specsD6_s18, specsD6_s19, specsD6_s20, specsD6_s21]
  | 16 => [specsD6_s22, specsD6_s23, specsD6_s24, specsD6_s25, specsD6_s26, specsD6_s27]
  | 17 => [specsD6_s28, specsD6_s29, specsD6_s30, specsD6_s31]
  | 18 => [specsD6_s31, specsD6_s32, specsD6_s33, specsD6_s34]
  | 19 => [specsD6_s34]
  | 20 => [specsD6_s34]
  | 21 => [specsD6_s34, specsD6_s35]
  | 22 => [specsD6_s35]
  | 23 => [specsD6_s35]
  | 24 => [specsD6_s35]
  | 25 => [specsD6_s35]
  | 26 => [specsD6_s35, specsD6_s36]
  | 27 => [specsD6_s36]
  | 28 => [specsD6_s36]
  | 29 => [specsD6_s36]
  | 30 => [specsD6_s36]
  | _ => []

private theorem shardBucketByN_mem {n : Nat} {s : Nat × Nat × LeafModeD6}
    (h : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = s)) = true) :
    s ∈ specsD6List := by
  rcases List.any_eq_true.mp h with ⟨sh, hsh_mem, hq⟩
  rcases List.any_eq_true.mp hq with ⟨q, hq_mem, hq_eq⟩
  simp only [decide_eq_true_eq] at hq_eq
  subst hq_eq
  by_cases hn7 : n = 7
  · subst hn7
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s01_specs hq_mem
  by_cases hn8 : n = 8
  · subst hn8
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s01_specs hq_mem
  by_cases hn9 : n = 9
  · subst hn9
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s01_specs hq_mem
  by_cases hn10 : n = 10
  · subst hn10
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl
    · exact mem_s01_specs hq_mem
    · exact mem_s02_specs hq_mem
  by_cases hn11 : n = 11
  · subst hn11
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl
    · exact mem_s02_specs hq_mem
    · exact mem_s03_specs hq_mem
    · exact mem_s04_specs hq_mem
  by_cases hn12 : n = 12
  · subst hn12
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl
    · exact mem_s04_specs hq_mem
    · exact mem_s05_specs hq_mem
    · exact mem_s06_specs hq_mem
  by_cases hn13 : n = 13
  · subst hn13
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl | rfl
    · exact mem_s07_specs hq_mem
    · exact mem_s08_specs hq_mem
    · exact mem_s09_specs hq_mem
    · exact mem_s10_specs hq_mem
    · exact mem_s11_specs hq_mem
  by_cases hn14 : n = 14
  · subst hn14
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl | rfl
    · exact mem_s12_specs hq_mem
    · exact mem_s13_specs hq_mem
    · exact mem_s14_specs hq_mem
    · exact mem_s15_specs hq_mem
    · exact mem_s16_specs hq_mem
  by_cases hn15 : n = 15
  · subst hn15
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl | rfl
    · exact mem_s17_specs hq_mem
    · exact mem_s18_specs hq_mem
    · exact mem_s19_specs hq_mem
    · exact mem_s20_specs hq_mem
    · exact mem_s21_specs hq_mem
  by_cases hn16 : n = 16
  · subst hn16
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_s22_specs hq_mem
    · exact mem_s23_specs hq_mem
    · exact mem_s24_specs hq_mem
    · exact mem_s25_specs hq_mem
    · exact mem_s26_specs hq_mem
    · exact mem_s27_specs hq_mem
  by_cases hn17 : n = 17
  · subst hn17
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl
    · exact mem_s28_specs hq_mem
    · exact mem_s29_specs hq_mem
    · exact mem_s30_specs hq_mem
    · exact mem_s31_specs hq_mem
  by_cases hn18 : n = 18
  · subst hn18
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl | rfl | rfl
    · exact mem_s31_specs hq_mem
    · exact mem_s32_specs hq_mem
    · exact mem_s33_specs hq_mem
    · exact mem_s34_specs hq_mem
  by_cases hn19 : n = 19
  · subst hn19
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s34_specs hq_mem
  by_cases hn20 : n = 20
  · subst hn20
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s34_specs hq_mem
  by_cases hn21 : n = 21
  · subst hn21
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl
    · exact mem_s34_specs hq_mem
    · exact mem_s35_specs hq_mem
  by_cases hn22 : n = 22
  · subst hn22
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s35_specs hq_mem
  by_cases hn23 : n = 23
  · subst hn23
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s35_specs hq_mem
  by_cases hn24 : n = 24
  · subst hn24
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s35_specs hq_mem
  by_cases hn25 : n = 25
  · subst hn25
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s35_specs hq_mem
  by_cases hn26 : n = 26
  · subst hn26
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rcases hsh_mem with rfl | rfl
    · exact mem_s35_specs hq_mem
    · exact mem_s36_specs hq_mem
  by_cases hn27 : n = 27
  · subst hn27
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s36_specs hq_mem
  by_cases hn28 : n = 28
  · subst hn28
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s36_specs hq_mem
  by_cases hn29 : n = 29
  · subst hn29
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s36_specs hq_mem
  by_cases hn30 : n = 30
  · subst hn30
    simp only [shardBucketByN, List.mem_cons, List.not_mem_nil, or_false] at hsh_mem
    rw [hsh_mem] at hq_mem; exact mem_s36_specs hq_mem
  unfold shardBucketByN at hsh_mem
  split at hsh_mem <;> simp_all

theorem spec_r6_unsplit_mem {n : Nat} (h1 : 7 ≤ n) (h2 : n ≤ 22) :
    (n, 6, LeafModeD6.unsplit) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = (n, 6, LeafModeD6.unsplit))) = true := by
    by_cases hr0 : n ≤ 14
    · have hall : (List.range 8).all (fun i => (shardBucketByN (7 + i)).any fun sh => sh.any fun q => decide (q = (7 + i, 6, LeafModeD6.unsplit))) = true := by decide
      have hi := List.all_eq_true.mp hall (n - 7) (List.mem_range.mpr (by omega))
      have hnp : 7 + (n - 7) = n := by omega
      rw [hnp] at hi; exact hi
    · have hall : (List.range 8).all (fun i => (shardBucketByN (15 + i)).any fun sh => sh.any fun q => decide (q = (15 + i, 6, LeafModeD6.unsplit))) = true := by decide
      have hi := List.all_eq_true.mp hall (n - 15) (List.mem_range.mpr (by omega))
      have hnp : 15 + (n - 15) = n := by omega
      rw [hnp] at hi; exact hi
  exact shardBucketByN_mem hgo

theorem spec_r7_unsplit_mem {n : Nat} (h : (7 ≤ n ∧ n ≤ 11) ∨ (22 ≤ n ∧ n ≤ 26)) :
    (n, 7, LeafModeD6.unsplit) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q => decide (q = (n, 7, LeafModeD6.unsplit))) = true := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hall : (List.range 5).all (fun i => (shardBucketByN (7 + i)).any fun sh => sh.any fun q => decide (q = (7 + i, 7, LeafModeD6.unsplit))) = true := by decide
      have hi := List.all_eq_true.mp hall (n - 7) (List.mem_range.mpr (by omega))
      have hnp : 7 + (n - 7) = n := by omega
      rw [hnp] at hi; exact hi
    · have hall : (List.range 5).all (fun i => (shardBucketByN (22 + i)).any fun sh => sh.any fun q => decide (q = (22 + i, 7, LeafModeD6.unsplit))) = true := by decide
      have hi := List.all_eq_true.mp hall (n - 22) (List.mem_range.mpr (by omega))
      have hnp : 22 + (n - 22) = n := by omega
      rw [hnp] at hi; exact hi
  exact shardBucketByN_mem hgo

theorem spec_r7_light_mem {n k11 k10 k01 : Nat} (h1 : 12 ≤ n) (h2 : n ≤ 21)
    (hsum : k11 + k10 + k01 = 5) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :
    (n, 7, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q =>
      decide (q = (n, 7, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))))) = true := by
    by_cases hr0 : n ≤ 16
    · have hall : (List.range 5).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
        let c := 5 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 5 then
          (shardBucketByN (12 + i)).any fun sh => sh.any fun q =>
            decide (q = (12 + i, 7, LeafModeD6.light a b c (decide (a = 0 ∧ 12 + i ≤ 24))))
        else true) = true := by decide
      have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 12) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
      dsimp only at hi
      have hc : 5 - k11 - k10 = k01 := by omega
      have hnp : 12 + (n - 12) = n := by omega
      rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
      exact hi
    · have hall : (List.range 5).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
        let c := 5 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 5 then
          (shardBucketByN (17 + i)).any fun sh => sh.any fun q =>
            decide (q = (17 + i, 7, LeafModeD6.light a b c (decide (a = 0 ∧ 17 + i ≤ 24))))
        else true) = true := by decide
      have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 17) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
      dsimp only at hi
      have hc : 5 - k11 - k10 = k01 := by omega
      have hnp : 17 + (n - 17) = n := by omega
      rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
      exact hi
  exact shardBucketByN_mem hgo

theorem spec_r8_light_mem {n k11 k10 k01 : Nat} (h1 : 8 ≤ n) (h2 : n ≤ 30)
    (hsum : k11 + k10 + k01 = 6) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :
    (n, 8, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q =>
      decide (q = (n, 8, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))))) = true := by
    by_cases hr0 : n ≤ 12
    · have hall : (List.range 5).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
        let c := 6 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 6 then
          (shardBucketByN (8 + i)).any fun sh => sh.any fun q =>
            decide (q = (8 + i, 8, LeafModeD6.light a b c (decide (a = 0 ∧ 8 + i ≤ 24))))
        else true) = true := by decide
      have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 8) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
      dsimp only at hi
      have hc : 6 - k11 - k10 = k01 := by omega
      have hnp : 8 + (n - 8) = n := by omega
      rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
      exact hi
    ·
      by_cases hr1 : n ≤ 17
      · have hall : (List.range 5).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
          let c := 6 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 6 then
            (shardBucketByN (13 + i)).any fun sh => sh.any fun q =>
              decide (q = (13 + i, 8, LeafModeD6.light a b c (decide (a = 0 ∧ 13 + i ≤ 24))))
          else true) = true := by decide
        have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 13) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
        dsimp only at hi
        have hc : 6 - k11 - k10 = k01 := by omega
        have hnp : 13 + (n - 13) = n := by omega
        rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
        exact hi
      ·
        by_cases hr2 : n ≤ 22
        · have hall : (List.range 5).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
            let c := 6 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 6 then
              (shardBucketByN (18 + i)).any fun sh => sh.any fun q =>
                decide (q = (18 + i, 8, LeafModeD6.light a b c (decide (a = 0 ∧ 18 + i ≤ 24))))
            else true) = true := by decide
          have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 18) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
          dsimp only at hi
          have hc : 6 - k11 - k10 = k01 := by omega
          have hnp : 18 + (n - 18) = n := by omega
          rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
          exact hi
        ·
          by_cases hr3 : n ≤ 26
          · have hall : (List.range 4).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
              let c := 6 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 6 then
                (shardBucketByN (23 + i)).any fun sh => sh.any fun q =>
                  decide (q = (23 + i, 8, LeafModeD6.light a b c (decide (a = 0 ∧ 23 + i ≤ 24))))
              else true) = true := by decide
            have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 23) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
            dsimp only at hi
            have hc : 6 - k11 - k10 = k01 := by omega
            have hnp : 23 + (n - 23) = n := by omega
            rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
            exact hi
          · have hall : (List.range 4).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
              let c := 6 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 6 then
                (shardBucketByN (27 + i)).any fun sh => sh.any fun q =>
                  decide (q = (27 + i, 8, LeafModeD6.light a b c (decide (a = 0 ∧ 27 + i ≤ 24))))
              else true) = true := by decide
            have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 27) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
            dsimp only at hi
            have hc : 6 - k11 - k10 = k01 := by omega
            have hnp : 27 + (n - 27) = n := by omega
            rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
            exact hi
  exact shardBucketByN_mem hgo

def maxOr9Bool (k11 k10 k01 : Nat) : Nat :=
  if k11 = 0 ∧ k10 = 4 ∧ k01 = 3 then 5
  else if k11 = 0 ∧ k10 = 5 ∧ k01 = 2 then 4
  else if k11 = 1 ∧ k10 = 4 ∧ k01 = 2 then 3
  else if k11 = 1 ∧ k10 = 3 ∧ k01 = 3 then 2
  else if k11 = 2 ∧ k10 = 3 ∧ k01 = 2 then 1
  else 0

theorem spec_r9_light_mem {n k11 k10 k01 : Nat} (h1 : 9 ≤ n) (h2 : n - 9 ≤ maxOr9Bool k11 k10 k01)
    (hsum : k11 + k10 + k01 = 7) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :
    (n, 9, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by
  have hmax_le : maxOr9Bool k11 k10 k01 ≤ 5 := by
    unfold maxOr9Bool; split; omega; split; omega; split; omega; split; omega; split; omega; omega
  have hall : (List.range 6).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
      let c := 7 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 7 ∧ i ≤ maxOr9Bool a b c then
        (shardBucketByN (9 + i)).any fun sh => sh.any fun q =>
          decide (q = (9 + i, 9, LeafModeD6.light a b c (decide (a = 0 ∧ 9 + i ≤ 24))))
      else true) = true := by decide
  have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 9) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
  dsimp only at hi
  have hc : 7 - k11 - k10 = k01 := by omega
  have hnp : 9 + (n - 9) = n := by omega
  rw [hc, if_pos ⟨hd0, hd1, hord, hsum, h2⟩, hnp] at hi
  exact shardBucketByN_mem hi

theorem spec_r10_light_mem {n k11 k10 k01 : Nat} (h1 : 10 ≤ n) (h2 : n ≤ 12)
    (hk11 : 2 ≤ k11 → n = 10)
    (hsum : k11 + k10 + k01 = 8) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :
    (n, 10, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q =>
      decide (q = (n, 10, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))))) = true := by
    have hall : (List.range 3).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
      let c := 8 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 8 ∧ (2 ≤ a → i = 0) then
        (shardBucketByN (10 + i)).any fun sh => sh.any fun q =>
          decide (q = (10 + i, 10, LeafModeD6.light a b c (decide (a = 0 ∧ 10 + i ≤ 24))))
      else true) = true := by decide
    have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 10) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
    dsimp only at hi
    have hc : 8 - k11 - k10 = k01 := by omega
    have hnp : 10 + (n - 10) = n := by omega
    rw [hc, if_pos ⟨hd0, hd1, hord, hsum, fun h => by have := hk11 h; omega⟩, hnp] at hi
    exact hi
  exact shardBucketByN_mem hgo

theorem spec_r11_light_mem {n k11 k10 k01 : Nat} (h1 : 11 ≤ n) (h2 : n ≤ 13)
    (hsum : k11 + k10 + k01 = 9) (hd0 : k11 + k10 ≤ 5) (hd1 : k11 + k01 ≤ 5) (hord : k01 ≤ k10) :
    (n, 11, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))) ∈ specsD6List := by
  have hgo : (shardBucketByN n).any (fun sh => sh.any fun q =>
      decide (q = (n, 11, LeafModeD6.light k11 k10 k01 (decide (k11 = 0 ∧ n ≤ 24))))) = true := by
    have hall : (List.range 3).all (fun i => (List.range 6).all fun a => (List.range 6).all fun b =>
      let c := 9 - a - b; if a + b ≤ 5 ∧ a + c ≤ 5 ∧ c ≤ b ∧ a + b + c = 9 then
        (shardBucketByN (11 + i)).any fun sh => sh.any fun q =>
          decide (q = (11 + i, 11, LeafModeD6.light a b c (decide (a = 0 ∧ 11 + i ≤ 24))))
      else true) = true := by decide
    have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall (n - 11) (List.mem_range.mpr (by omega))) k11 (List.mem_range.mpr (by omega))) k10 (List.mem_range.mpr (by omega))
    dsimp only at hi
    have hc : 9 - k11 - k10 = k01 := by omega
    have hnp : 11 + (n - 11) = n := by omega
    rw [hc, if_pos ⟨hd0, hd1, hord, hsum⟩, hnp] at hi
    exact hi
  exact shardBucketByN_mem hgo

theorem spec_r12_light_mem {n : Nat} (h1 : 12 ≤ n) (h2 : n ≤ 13) :
    (n, 12, LeafModeD6.r12Light) ∈ specsD6List := by
  have hall : (List.range 2).all (fun i => (shardBucketByN (12 + i)).any fun sh => sh.any fun q => decide (q = (12 + i, 12, LeafModeD6.r12Light))) = true := by decide
  have hi := List.all_eq_true.mp hall (n - 12) (List.mem_range.mpr (by omega))
  have hnp : 12 + (n - 12) = n := by omega
  rw [hnp] at hi; exact shardBucketByN_mem hi

end

end D6
