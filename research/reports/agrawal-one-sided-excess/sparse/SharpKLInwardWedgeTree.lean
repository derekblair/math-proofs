import SharpKLInwardWedgeCoverBase
import SharpKLInwardWedgeLeaves0
import SharpKLInwardWedgeLeaves1
import SharpKLInwardWedgeLeaves2
import SharpKLInwardWedgeLeaves3
import SharpKLInwardWedgeLeaves4
import SharpKLInwardWedgeLeaves5
import SharpKLInwardWedgeLeaves6
import SharpKLInwardWedgeLeaves7

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem wedgeNode4 : WedgeBoxCertified 32 192 32 72 := by
  have h : wedgePrefixNumer18 512 3072 98304 32 72 16384 ∈ wedgeLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch0 (wedgePrefixNumer18 512 3072 98304 32 72 16384) wedgeLeafBatch0_ok h
  exact @wedgeBox_leaf 512 3072 98304 32 72 32 192
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode5 : WedgeBoxCertified 32 192 72 160 := by
  have h : wedgePrefixNumer18 512 3072 98304 72 160 16384 ∈ wedgeLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch0 (wedgePrefixNumer18 512 3072 98304 72 160 16384) wedgeLeafBatch0_ok h
  exact @wedgeBox_leaf 512 3072 98304 72 160 32 192
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode3 : WedgeBoxCertified 32 192 32 160 := wedgeBox_splitA wedgeNode4 wedgeNode5

theorem wedgeNode6 : WedgeBoxCertified 192 16384 32 160 := wedgeBox_skip (by norm_num)

theorem wedgeNode2 : WedgeBoxCertified 32 16384 32 160 := wedgeBox_splitQ wedgeNode3 wedgeNode6

theorem wedgeNode9 : WedgeBoxCertified 32 864 160 352 := by
  have h : wedgePrefixNumer18 128 3456 24576 160 352 16384 ∈ wedgeLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch0 (wedgePrefixNumer18 128 3456 24576 160 352 16384) wedgeLeafBatch0_ok h
  exact @wedgeBox_leaf 128 3456 24576 160 352 32 864
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode10 : WedgeBoxCertified 32 864 352 768 := by
  have h : wedgePrefixNumer18 128 3456 24576 352 768 16384 ∈ wedgeLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch0 (wedgePrefixNumer18 128 3456 24576 352 768 16384) wedgeLeafBatch0_ok h
  exact @wedgeBox_leaf 128 3456 24576 352 768 32 864
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode8 : WedgeBoxCertified 32 864 160 768 := wedgeBox_splitA wedgeNode9 wedgeNode10

theorem wedgeNode11 : WedgeBoxCertified 864 16384 160 768 := wedgeBox_skip (by norm_num)

theorem wedgeNode7 : WedgeBoxCertified 32 16384 160 768 := wedgeBox_splitQ wedgeNode8 wedgeNode11

theorem wedgeNode1 : WedgeBoxCertified 32 16384 32 768 := wedgeBox_splitA wedgeNode2 wedgeNode7

theorem wedgeNode16 : WedgeBoxCertified 32 3840 768 1088 := by
  have h : wedgePrefixNumer18 32 3840 6144 768 1088 16384 ∈ wedgeLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch0 (wedgePrefixNumer18 32 3840 6144 768 1088 16384) wedgeLeafBatch0_ok h
  exact @wedgeBox_leaf 32 3840 6144 768 1088 32 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode17 : WedgeBoxCertified 32 3840 1088 1664 := by
  have h : wedgePrefixNumer18 32 3840 6144 1088 1664 16384 ∈ wedgeLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch1 (wedgePrefixNumer18 32 3840 6144 1088 1664 16384) wedgeLeafBatch1_ok h
  exact @wedgeBox_leaf 32 3840 6144 1088 1664 32 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode15 : WedgeBoxCertified 32 3840 768 1664 := wedgeBox_splitA wedgeNode16 wedgeNode17

theorem wedgeNode20 : WedgeBoxCertified 32 1248 1664 2432 := by
  have h : wedgePrefixNumer18 128 4992 24576 1664 2432 16384 ∈ wedgeLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch1 (wedgePrefixNumer18 128 4992 24576 1664 2432 16384) wedgeLeafBatch1_ok h
  exact @wedgeBox_leaf 128 4992 24576 1664 2432 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode21 : WedgeBoxCertified 1248 3840 1664 2432 := by
  have h : wedgePrefixNumer18 832 2560 4096 1664 2432 16384 ∈ wedgeLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch1 (wedgePrefixNumer18 832 2560 4096 1664 2432 16384) wedgeLeafBatch1_ok h
  exact @wedgeBox_leaf 832 2560 4096 1664 2432 1248 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode19 : WedgeBoxCertified 32 3840 1664 2432 := wedgeBox_splitQ wedgeNode20 wedgeNode21

theorem wedgeNode23 : WedgeBoxCertified 32 1248 2432 3584 := by
  have h : wedgePrefixNumer18 128 4992 24576 2432 3584 16384 ∈ wedgeLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch1 (wedgePrefixNumer18 128 4992 24576 2432 3584 16384) wedgeLeafBatch1_ok h
  exact @wedgeBox_leaf 128 4992 24576 2432 3584 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode24 : WedgeBoxCertified 1248 3840 2432 3584 := by
  have h : wedgePrefixNumer18 832 2560 4096 2432 3584 16384 ∈ wedgeLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch1 (wedgePrefixNumer18 832 2560 4096 2432 3584 16384) wedgeLeafBatch1_ok h
  exact @wedgeBox_leaf 832 2560 4096 2432 3584 1248 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode22 : WedgeBoxCertified 32 3840 2432 3584 := wedgeBox_splitQ wedgeNode23 wedgeNode24

theorem wedgeNode18 : WedgeBoxCertified 32 3840 1664 3584 := wedgeBox_splitA wedgeNode19 wedgeNode22

theorem wedgeNode14 : WedgeBoxCertified 32 3840 768 3584 := wedgeBox_splitA wedgeNode15 wedgeNode18

theorem wedgeNode25 : WedgeBoxCertified 3840 16384 768 3584 := wedgeBox_skip (by norm_num)

theorem wedgeNode13 : WedgeBoxCertified 32 16384 768 3584 := wedgeBox_splitQ wedgeNode14 wedgeNode25

theorem wedgeNode30 : WedgeBoxCertified 32 1248 3584 5376 := by
  have h : wedgePrefixNumer18 128 4992 24576 3584 5376 16384 ∈ wedgeLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch2 (wedgePrefixNumer18 128 4992 24576 3584 5376 16384) wedgeLeafBatch2_ok h
  exact @wedgeBox_leaf 128 4992 24576 3584 5376 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode31 : WedgeBoxCertified 1248 3840 3584 5376 := by
  have h : wedgePrefixNumer18 832 2560 4096 3584 5376 16384 ∈ wedgeLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch2 (wedgePrefixNumer18 832 2560 4096 3584 5376 16384) wedgeLeafBatch2_ok h
  exact @wedgeBox_leaf 832 2560 4096 3584 5376 1248 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode29 : WedgeBoxCertified 32 3840 3584 5376 := wedgeBox_splitQ wedgeNode30 wedgeNode31

theorem wedgeNode33 : WedgeBoxCertified 32 1248 5376 7680 := by
  have h : wedgePrefixNumer18 128 4992 24576 5376 7680 16384 ∈ wedgeLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch2 (wedgePrefixNumer18 128 4992 24576 5376 7680 16384) wedgeLeafBatch2_ok h
  exact @wedgeBox_leaf 128 4992 24576 5376 7680 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode35 : WedgeBoxCertified 1248 2208 5376 7680 := by
  have h : wedgePrefixNumer18 1664 2944 8192 5376 7680 16384 ∈ wedgeLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch2 (wedgePrefixNumer18 1664 2944 8192 5376 7680 16384) wedgeLeafBatch2_ok h
  exact @wedgeBox_leaf 1664 2944 8192 5376 7680 1248 2208
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode36 : WedgeBoxCertified 2208 3840 5376 7680 := by
  have h : wedgePrefixNumer18 736 1280 2048 5376 7680 16384 ∈ wedgeLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch2 (wedgePrefixNumer18 736 1280 2048 5376 7680 16384) wedgeLeafBatch2_ok h
  exact @wedgeBox_leaf 736 1280 2048 5376 7680 2208 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode34 : WedgeBoxCertified 1248 3840 5376 7680 := wedgeBox_splitQ wedgeNode35 wedgeNode36

theorem wedgeNode32 : WedgeBoxCertified 32 3840 5376 7680 := wedgeBox_splitQ wedgeNode33 wedgeNode34

theorem wedgeNode28 : WedgeBoxCertified 32 3840 3584 7680 := wedgeBox_splitA wedgeNode29 wedgeNode32

theorem wedgeNode40 : WedgeBoxCertified 3840 6144 3584 5376 := by
  have h : wedgePrefixNumer18 320 512 512 3584 5376 16384 ∈ wedgeLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch3 (wedgePrefixNumer18 320 512 512 3584 5376 16384) wedgeLeafBatch3_ok h
  exact @wedgeBox_leaf 320 512 512 3584 5376 3840 6144
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode41 : WedgeBoxCertified 6144 8064 3584 5376 := wedgeBox_skip (by norm_num)

theorem wedgeNode39 : WedgeBoxCertified 3840 8064 3584 5376 := wedgeBox_splitQ wedgeNode40 wedgeNode41

theorem wedgeNode43 : WedgeBoxCertified 3840 6144 5376 7680 := by
  have h : wedgePrefixNumer18 320 512 512 5376 7680 16384 ∈ wedgeLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch3 (wedgePrefixNumer18 320 512 512 5376 7680 16384) wedgeLeafBatch3_ok h
  exact @wedgeBox_leaf 320 512 512 5376 7680 3840 6144
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode44 : WedgeBoxCertified 6144 8064 5376 7680 := by
  have h : wedgePrefixNumer18 256 336 256 5376 7680 16384 ∈ wedgeLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch3 (wedgePrefixNumer18 256 336 256 5376 7680 16384) wedgeLeafBatch3_ok h
  exact @wedgeBox_leaf 256 336 256 5376 7680 6144 8064
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode42 : WedgeBoxCertified 3840 8064 5376 7680 := wedgeBox_splitQ wedgeNode43 wedgeNode44

theorem wedgeNode38 : WedgeBoxCertified 3840 8064 3584 7680 := wedgeBox_splitA wedgeNode39 wedgeNode42

theorem wedgeNode45 : WedgeBoxCertified 8064 16384 3584 7680 := wedgeBox_skip (by norm_num)

theorem wedgeNode37 : WedgeBoxCertified 3840 16384 3584 7680 := wedgeBox_splitQ wedgeNode38 wedgeNode45

theorem wedgeNode27 : WedgeBoxCertified 32 16384 3584 7680 := wedgeBox_splitQ wedgeNode28 wedgeNode37

theorem wedgeNode50 : WedgeBoxCertified 32 1248 7680 9216 := by
  have h : wedgePrefixNumer18 128 4992 24576 7680 9216 16384 ∈ wedgeLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch3 (wedgePrefixNumer18 128 4992 24576 7680 9216 16384) wedgeLeafBatch3_ok h
  exact @wedgeBox_leaf 128 4992 24576 7680 9216 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode51 : WedgeBoxCertified 1248 3840 7680 9216 := by
  have h : wedgePrefixNumer18 832 2560 4096 7680 9216 16384 ∈ wedgeLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch3 (wedgePrefixNumer18 832 2560 4096 7680 9216 16384) wedgeLeafBatch3_ok h
  exact @wedgeBox_leaf 832 2560 4096 7680 9216 1248 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode49 : WedgeBoxCertified 32 3840 7680 9216 := wedgeBox_splitQ wedgeNode50 wedgeNode51

theorem wedgeNode53 : WedgeBoxCertified 32 1248 9216 11776 := by
  have h : wedgePrefixNumer18 128 4992 24576 9216 11776 16384 ∈ wedgeLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch4 (wedgePrefixNumer18 128 4992 24576 9216 11776 16384) wedgeLeafBatch4_ok h
  exact @wedgeBox_leaf 128 4992 24576 9216 11776 32 1248
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode55 : WedgeBoxCertified 1248 2208 9216 11776 := by
  have h : wedgePrefixNumer18 1664 2944 8192 9216 11776 16384 ∈ wedgeLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch4 (wedgePrefixNumer18 1664 2944 8192 9216 11776 16384) wedgeLeafBatch4_ok h
  exact @wedgeBox_leaf 1664 2944 8192 9216 11776 1248 2208
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode56 : WedgeBoxCertified 2208 3840 9216 11776 := by
  have h : wedgePrefixNumer18 736 1280 2048 9216 11776 16384 ∈ wedgeLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch4 (wedgePrefixNumer18 736 1280 2048 9216 11776 16384) wedgeLeafBatch4_ok h
  exact @wedgeBox_leaf 736 1280 2048 9216 11776 2208 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode54 : WedgeBoxCertified 1248 3840 9216 11776 := wedgeBox_splitQ wedgeNode55 wedgeNode56

theorem wedgeNode52 : WedgeBoxCertified 32 3840 9216 11776 := wedgeBox_splitQ wedgeNode53 wedgeNode54

theorem wedgeNode48 : WedgeBoxCertified 32 3840 7680 11776 := wedgeBox_splitA wedgeNode49 wedgeNode52

theorem wedgeNode58 : WedgeBoxCertified 32 144 11776 16384 := by
  have h : wedgePrefixNumer18 1024 4608 196608 11776 16384 16384 ∈ wedgeLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch4 (wedgePrefixNumer18 1024 4608 196608 11776 16384 16384) wedgeLeafBatch4_ok h
  exact @wedgeBox_leaf 1024 4608 196608 11776 16384 32 144
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode60 : WedgeBoxCertified 144 1632 11776 16384 := by
  have h : wedgePrefixNumer18 1536 17408 65536 11776 16384 16384 ∈ wedgeLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch4 (wedgePrefixNumer18 1536 17408 65536 11776 16384 16384) wedgeLeafBatch4_ok h
  exact @wedgeBox_leaf 1536 17408 65536 11776 16384 144 1632
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode62 : WedgeBoxCertified 1632 2496 11776 16384 := by
  have h : wedgePrefixNumer18 1088 1664 4096 11776 16384 16384 ∈ wedgeLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch5 (wedgePrefixNumer18 1088 1664 4096 11776 16384 16384) wedgeLeafBatch5_ok h
  exact @wedgeBox_leaf 1088 1664 4096 11776 16384 1632 2496
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode63 : WedgeBoxCertified 2496 3840 11776 16384 := by
  have h : wedgePrefixNumer18 832 1280 2048 11776 16384 16384 ∈ wedgeLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch5 (wedgePrefixNumer18 832 1280 2048 11776 16384 16384) wedgeLeafBatch5_ok h
  exact @wedgeBox_leaf 832 1280 2048 11776 16384 2496 3840
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode61 : WedgeBoxCertified 1632 3840 11776 16384 := wedgeBox_splitQ wedgeNode62 wedgeNode63

theorem wedgeNode59 : WedgeBoxCertified 144 3840 11776 16384 := wedgeBox_splitQ wedgeNode60 wedgeNode61

theorem wedgeNode57 : WedgeBoxCertified 32 3840 11776 16384 := wedgeBox_splitQ wedgeNode58 wedgeNode59

theorem wedgeNode47 : WedgeBoxCertified 32 3840 7680 16384 := wedgeBox_splitA wedgeNode48 wedgeNode57

theorem wedgeNode67 : WedgeBoxCertified 3840 5376 7680 11776 := by
  have h : wedgePrefixNumer18 640 896 1024 7680 11776 16384 ∈ wedgeLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch5 (wedgePrefixNumer18 640 896 1024 7680 11776 16384) wedgeLeafBatch5_ok h
  exact @wedgeBox_leaf 640 896 1024 7680 11776 3840 5376
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode69 : WedgeBoxCertified 5376 8064 7680 9216 := by
  have h : wedgePrefixNumer18 448 672 512 7680 9216 16384 ∈ wedgeLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch5 (wedgePrefixNumer18 448 672 512 7680 9216 16384) wedgeLeafBatch5_ok h
  exact @wedgeBox_leaf 448 672 512 7680 9216 5376 8064
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode70 : WedgeBoxCertified 5376 8064 9216 11776 := by
  have h : wedgePrefixNumer18 448 672 512 9216 11776 16384 ∈ wedgeLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch5 (wedgePrefixNumer18 448 672 512 9216 11776 16384) wedgeLeafBatch5_ok h
  exact @wedgeBox_leaf 448 672 512 9216 11776 5376 8064
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode68 : WedgeBoxCertified 5376 8064 7680 11776 := wedgeBox_splitA wedgeNode69 wedgeNode70

theorem wedgeNode66 : WedgeBoxCertified 3840 8064 7680 11776 := wedgeBox_splitQ wedgeNode67 wedgeNode68

theorem wedgeNode73 : WedgeBoxCertified 3840 4992 11776 16384 := by
  have h : wedgePrefixNumer18 640 832 1024 11776 16384 16384 ∈ wedgeLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch6 (wedgePrefixNumer18 640 832 1024 11776 16384 16384) wedgeLeafBatch6_ok h
  exact @wedgeBox_leaf 640 832 1024 11776 16384 3840 4992
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode74 : WedgeBoxCertified 4992 6144 11776 16384 := by
  have h : wedgePrefixNumer18 416 512 512 11776 16384 16384 ∈ wedgeLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch6 (wedgePrefixNumer18 416 512 512 11776 16384 16384) wedgeLeafBatch6_ok h
  exact @wedgeBox_leaf 416 512 512 11776 16384 4992 6144
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode72 : WedgeBoxCertified 3840 6144 11776 16384 := wedgeBox_splitQ wedgeNode73 wedgeNode74

theorem wedgeNode75 : WedgeBoxCertified 6144 8064 11776 16384 := by
  have h : wedgePrefixNumer18 256 336 256 11776 16384 16384 ∈ wedgeLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch6 (wedgePrefixNumer18 256 336 256 11776 16384 16384) wedgeLeafBatch6_ok h
  exact @wedgeBox_leaf 256 336 256 11776 16384 6144 8064
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode71 : WedgeBoxCertified 3840 8064 11776 16384 := wedgeBox_splitQ wedgeNode72 wedgeNode75

theorem wedgeNode65 : WedgeBoxCertified 3840 8064 7680 16384 := wedgeBox_splitA wedgeNode66 wedgeNode71

theorem wedgeNode80 : WedgeBoxCertified 8064 10368 7680 9216 := by
  have h : wedgePrefixNumer18 336 432 256 7680 9216 16384 ∈ wedgeLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch6 (wedgePrefixNumer18 336 432 256 7680 9216 16384) wedgeLeafBatch6_ok h
  exact @wedgeBox_leaf 336 432 256 7680 9216 8064 10368
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode81 : WedgeBoxCertified 8064 10368 9216 11776 := by
  have h : wedgePrefixNumer18 336 432 256 9216 11776 16384 ∈ wedgeLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch6 (wedgePrefixNumer18 336 432 256 9216 11776 16384) wedgeLeafBatch6_ok h
  exact @wedgeBox_leaf 336 432 256 9216 11776 8064 10368
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode79 : WedgeBoxCertified 8064 10368 7680 11776 := wedgeBox_splitA wedgeNode80 wedgeNode81

theorem wedgeNode83 : WedgeBoxCertified 10368 13056 7680 10240 := wedgeBox_skip (by norm_num)

theorem wedgeNode84 : WedgeBoxCertified 10368 13056 10240 11776 := by
  have h : wedgePrefixNumer18 432 544 256 10240 11776 16384 ∈ wedgeLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch7 (wedgePrefixNumer18 432 544 256 10240 11776 16384) wedgeLeafBatch7_ok h
  exact @wedgeBox_leaf 432 544 256 10240 11776 10368 13056
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode82 : WedgeBoxCertified 10368 13056 7680 11776 := wedgeBox_splitA wedgeNode83 wedgeNode84

theorem wedgeNode78 : WedgeBoxCertified 8064 13056 7680 11776 := wedgeBox_splitQ wedgeNode79 wedgeNode82

theorem wedgeNode85 : WedgeBoxCertified 13056 16384 7680 11776 := wedgeBox_skip (by norm_num)

theorem wedgeNode77 : WedgeBoxCertified 8064 16384 7680 11776 := wedgeBox_splitQ wedgeNode78 wedgeNode85

theorem wedgeNode88 : WedgeBoxCertified 8064 9600 11776 16384 := by
  have h : wedgePrefixNumer18 336 400 256 11776 16384 16384 ∈ wedgeLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch7 (wedgePrefixNumer18 336 400 256 11776 16384 16384) wedgeLeafBatch7_ok h
  exact @wedgeBox_leaf 336 400 256 11776 16384 8064 9600
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode89 : WedgeBoxCertified 9600 11136 11776 16384 := by
  have h : wedgePrefixNumer18 400 464 256 11776 16384 16384 ∈ wedgeLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch7 (wedgePrefixNumer18 400 464 256 11776 16384 16384) wedgeLeafBatch7_ok h
  exact @wedgeBox_leaf 400 464 256 11776 16384 9600 11136
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode87 : WedgeBoxCertified 8064 11136 11776 16384 := wedgeBox_splitQ wedgeNode88 wedgeNode89

theorem wedgeNode91 : WedgeBoxCertified 11136 13056 11776 16384 := by
  have h : wedgePrefixNumer18 464 544 256 11776 16384 16384 ∈ wedgeLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch7 (wedgePrefixNumer18 464 544 256 11776 16384 16384) wedgeLeafBatch7_ok h
  exact @wedgeBox_leaf 464 544 256 11776 16384 11136 13056
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode93 : WedgeBoxCertified 13056 16384 11776 12800 := wedgeBox_skip (by norm_num)

theorem wedgeNode94 : WedgeBoxCertified 13056 16384 12800 16384 := by
  have h : wedgePrefixNumer18 102 128 48 12800 16384 16384 ∈ wedgeLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @wedge_numeric_of_mem wedgeLeafBatch7 (wedgePrefixNumer18 102 128 48 12800 16384 16384) wedgeLeafBatch7_ok h
  exact @wedgeBox_leaf 102 128 48 12800 16384 13056 16384
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) ok

theorem wedgeNode92 : WedgeBoxCertified 13056 16384 11776 16384 := wedgeBox_splitA wedgeNode93 wedgeNode94

theorem wedgeNode90 : WedgeBoxCertified 11136 16384 11776 16384 := wedgeBox_splitQ wedgeNode91 wedgeNode92

theorem wedgeNode86 : WedgeBoxCertified 8064 16384 11776 16384 := wedgeBox_splitQ wedgeNode87 wedgeNode90

theorem wedgeNode76 : WedgeBoxCertified 8064 16384 7680 16384 := wedgeBox_splitA wedgeNode77 wedgeNode86

theorem wedgeNode64 : WedgeBoxCertified 3840 16384 7680 16384 := wedgeBox_splitQ wedgeNode65 wedgeNode76

theorem wedgeNode46 : WedgeBoxCertified 32 16384 7680 16384 := wedgeBox_splitQ wedgeNode47 wedgeNode64

theorem wedgeNode26 : WedgeBoxCertified 32 16384 3584 16384 := wedgeBox_splitA wedgeNode27 wedgeNode46

theorem wedgeNode12 : WedgeBoxCertified 32 16384 768 16384 := wedgeBox_splitA wedgeNode13 wedgeNode26

theorem wedgeNode0 : WedgeBoxCertified 32 16384 32 16384 := wedgeBox_splitA wedgeNode1 wedgeNode12

theorem inward_wedge_prefix {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp₁ : p<1) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc (1/192) (8/3)) (haq : (3/8)*((n:ℝ)*p)≤a) :
    2*sqrt a*(∑ j ∈ Finset.range 768, fittedMass n j*gatedKernel n j p a)≤16/25 := by
  have hA : (1/512:ℝ)≤a := by linarith only [haq,hq.1]
  apply @wedgeNode0 n p a hn hp hp₁ _ _ haq
  · convert hq using 1 <;> norm_num
  · convert (show a∈Icc (1/512:ℝ) 1 from ⟨hA,ha.2⟩) using 1 <;> norm_num

#print axioms inward_wedge_prefix
end SharpKL
