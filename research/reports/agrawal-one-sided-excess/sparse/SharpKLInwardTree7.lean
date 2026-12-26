import SharpKLInwardTree6

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode489 : InwardBoxCertified 4951760157141521099596496896 24758800785707605497982484480 4864 7424 :=
  inwardBox_splitP inwardNode490 inwardNode493

theorem inwardNode481 : InwardBoxCertified 4951760157141521099596496896 24758800785707605497982484480 3200 7424 :=
  inwardBox_splitT inwardNode482 inwardNode489

theorem inwardNode502 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 3200 4096 := by
  have h : (inwardTerminalNumer 10 16 256 800 1024 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 10 16 256 800 1024 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 10 16 256 800 1024 16 64 2 24758800785707605497982484480 39614081257132168796771975168 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode503 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 4096 4864 := by
  have h : (inwardTerminalNumer 10 16 256 1024 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 10 16 256 1024 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 10 16 256 1024 1216 16 64 2 24758800785707605497982484480 39614081257132168796771975168 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode501 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 3200 4864 :=
  inwardBox_splitT inwardNode502 inwardNode503

theorem inwardNode505 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 3200 4096 := by
  have h : (inwardTerminalNumer 8 11 128 800 1024 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 11 128 800 1024 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 11 128 800 1024 16 32 2 39614081257132168796771975168 54469361728556732095561465856 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode506 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 4096 4864 := by
  have h : (inwardTerminalNumer 8 11 128 1024 1216 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 11 128 1024 1216 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 11 128 1024 1216 16 32 2 39614081257132168796771975168 54469361728556732095561465856 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode504 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 3200 4864 :=
  inwardBox_splitT inwardNode505 inwardNode506

theorem inwardNode500 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 3200 4864 :=
  inwardBox_splitP inwardNode501 inwardNode504

theorem inwardNode509 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 4864 6144 := by
  have h : (inwardTerminalNumer 10 16 256 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 10 16 256 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 10 16 256 1216 1536 16 64 2 24758800785707605497982484480 39614081257132168796771975168 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode510 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 6144 7424 := by
  have h : (inwardTerminalNumer 10 16 256 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 10 16 256 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 10 16 256 1536 1856 16 64 2 24758800785707605497982484480 39614081257132168796771975168 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode508 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 4864 7424 :=
  inwardBox_splitT inwardNode509 inwardNode510

theorem inwardNode512 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 4864 6144 := by
  have h : (inwardTerminalNumer 8 11 128 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 11 128 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 11 128 1216 1536 16 64 2 39614081257132168796771975168 54469361728556732095561465856 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode513 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 6144 7424 := by
  have h : (inwardTerminalNumer 8 11 128 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 11 128 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 11 128 1536 1856 16 64 2 39614081257132168796771975168 54469361728556732095561465856 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode511 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 4864 7424 :=
  inwardBox_splitT inwardNode512 inwardNode513

theorem inwardNode507 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 4864 7424 :=
  inwardBox_splitP inwardNode508 inwardNode511

theorem inwardNode499 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 3200 7424 :=
  inwardBox_splitT inwardNode500 inwardNode507

theorem inwardNode518 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 3200 4096 := by
  have h : (inwardTerminalNumer 11 14 128 800 1024 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 11 14 128 800 1024 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 11 14 128 800 1024 16 32 2 54469361728556732095561465856 69324642199981295394350956544 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode519 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 3200 4096 := by
  have h : (inwardTerminalNumer 14 18 128 800 1024 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 14 18 128 800 1024 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 14 18 128 800 1024 16 64 2 69324642199981295394350956544 89131682828547379792736944128 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode517 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 3200 4096 :=
  inwardBox_splitP inwardNode518 inwardNode519

theorem inwardNode520 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 4096 4864 := by
  have h : (inwardTerminalNumer 11 18 128 1024 1216 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 11 18 128 1024 1216 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 11 18 128 1024 1216 16 128 2 54469361728556732095561465856 89131682828547379792736944128 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode516 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 3200 4864 :=
  inwardBox_splitT inwardNode517 inwardNode520

theorem inwardNode522 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 3200 4096 := by
  have h : (inwardTerminalNumer 9 12 64 800 1024 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 9 12 64 800 1024 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 9 12 64 800 1024 16 64 2 89131682828547379792736944128 118842243771396506390315925504 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode523 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 4096 4864 := by
  have h : (inwardTerminalNumer 9 12 64 1024 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 9 12 64 1024 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 9 12 64 1024 1216 16 64 2 89131682828547379792736944128 118842243771396506390315925504 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode521 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 3200 4864 :=
  inwardBox_splitT inwardNode522 inwardNode523

theorem inwardNode515 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 3200 4864 :=
  inwardBox_splitP inwardNode516 inwardNode521

theorem inwardNode527 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 4864 6144 := by
  have h : (inwardTerminalNumer 11 14 128 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 11 14 128 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 11 14 128 1216 1536 16 64 2 54469361728556732095561465856 69324642199981295394350956544 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode528 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 4864 6144 := by
  have h : (inwardTerminalNumer 14 18 128 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 14 18 128 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 14 18 128 1216 1536 16 64 2 69324642199981295394350956544 89131682828547379792736944128 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode526 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 4864 6144 :=
  inwardBox_splitP inwardNode527 inwardNode528

theorem inwardNode530 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 6144 7424 := by
  have h : (inwardTerminalNumer 11 14 128 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 11 14 128 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 11 14 128 1536 1856 16 64 2 54469361728556732095561465856 69324642199981295394350956544 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode531 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 6144 7424 := by
  have h : (inwardTerminalNumer 14 18 128 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 14 18 128 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 14 18 128 1536 1856 16 64 2 69324642199981295394350956544 89131682828547379792736944128 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode529 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 6144 7424 :=
  inwardBox_splitP inwardNode530 inwardNode531

theorem inwardNode525 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 4864 7424 :=
  inwardBox_splitT inwardNode526 inwardNode529

theorem inwardNode533 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 4864 6144 := by
  have h : (inwardTerminalNumer 9 12 64 1216 1536 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 9 12 64 1216 1536 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 9 12 64 1216 1536 16 128 2 89131682828547379792736944128 118842243771396506390315925504 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode534 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 6144 7424 := by
  have h : (inwardTerminalNumer 9 12 64 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 9 12 64 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 9 12 64 1536 1856 16 64 2 89131682828547379792736944128 118842243771396506390315925504 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode532 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 4864 7424 :=
  inwardBox_splitT inwardNode533 inwardNode534

theorem inwardNode524 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 4864 7424 :=
  inwardBox_splitP inwardNode525 inwardNode532

theorem inwardNode514 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 3200 7424 :=
  inwardBox_splitT inwardNode515 inwardNode524

theorem inwardNode498 : InwardBoxCertified 24758800785707605497982484480 118842243771396506390315925504 3200 7424 :=
  inwardBox_splitP inwardNode499 inwardNode514

theorem inwardNode480 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 3200 7424 :=
  inwardBox_splitP inwardNode481 inwardNode498

theorem inwardNode539 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 3200 4096 := by
  have h : (inwardTerminalNumer 12 16 64 800 1024 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 12 16 64 800 1024 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 12 16 64 800 1024 16 128 2 118842243771396506390315925504 158456325028528675187087900672 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode540 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 4096 4864 := by
  have h : (inwardTerminalNumer 12 16 64 1024 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 12 16 64 1024 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 12 16 64 1024 1216 16 64 2 118842243771396506390315925504 158456325028528675187087900672 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode538 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 3200 4864 :=
  inwardBox_splitT inwardNode539 inwardNode540

theorem inwardNode542 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 3200 3840 := by
  have h : (inwardTerminalNumer 8 10 32 800 960 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 8 10 32 800 960 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 8 10 32 800 960 16 64 2 158456325028528675187087900672 198070406285660843983859875840 3200 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode543 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 3840 4864 := by
  have h : (inwardTerminalNumer 8 10 32 960 1216 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 8 10 32 960 1216 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 8 10 32 960 1216 16 128 2 158456325028528675187087900672 198070406285660843983859875840 3840 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode541 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 3200 4864 :=
  inwardBox_splitT inwardNode542 inwardNode543

theorem inwardNode537 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 3200 4864 :=
  inwardBox_splitP inwardNode538 inwardNode541

theorem inwardNode547 : InwardBoxCertified 118842243771396506390315925504 138649284399962590788701913088 4864 6144 := by
  have h : (inwardTerminalNumer 12 14 64 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch16 (inwardTerminalNumer 12 14 64 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch16_ok h
  exact @inwardBox_leaf 12 14 64 1216 1536 16 64 2 118842243771396506390315925504 138649284399962590788701913088 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode548 : InwardBoxCertified 138649284399962590788701913088 158456325028528675187087900672 4864 6144 := by
  have h : (inwardTerminalNumer 14 16 64 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 14 16 64 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 14 16 64 1216 1536 16 64 2 138649284399962590788701913088 158456325028528675187087900672 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode546 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 4864 6144 :=
  inwardBox_splitP inwardNode547 inwardNode548

theorem inwardNode549 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 6144 7424 := by
  have h : (inwardTerminalNumer 12 16 64 1536 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 12 16 64 1536 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 12 16 64 1536 1856 16 128 2 118842243771396506390315925504 158456325028528675187087900672 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode545 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 4864 7424 :=
  inwardBox_splitT inwardNode546 inwardNode549

theorem inwardNode551 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 4864 6144 := by
  have h : (inwardTerminalNumer 8 10 32 1216 1536 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 8 10 32 1216 1536 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 8 10 32 1216 1536 16 128 2 158456325028528675187087900672 198070406285660843983859875840 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode552 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 6144 7424 := by
  have h : (inwardTerminalNumer 8 10 32 1536 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 8 10 32 1536 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 8 10 32 1536 1856 16 128 2 158456325028528675187087900672 198070406285660843983859875840 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode550 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 4864 7424 :=
  inwardBox_splitT inwardNode551 inwardNode552

theorem inwardNode544 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 4864 7424 :=
  inwardBox_splitP inwardNode545 inwardNode550

theorem inwardNode536 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 3200 7424 :=
  inwardBox_splitT inwardNode537 inwardNode544

theorem inwardNode557 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 3200 3840 := by
  have h : (inwardTerminalNumer 10 12 32 800 960 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 10 12 32 800 960 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 10 12 32 800 960 16 64 2 198070406285660843983859875840 237684487542793012780631851008 3200 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode558 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 3200 3840 := by
  have h : (inwardTerminalNumer 12 13 32 800 960 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 12 13 32 800 960 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 12 13 32 800 960 16 32 2 237684487542793012780631851008 257491528171359097179017838592 3200 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode556 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 3200 3840 :=
  inwardBox_splitP inwardNode557 inwardNode558

theorem inwardNode560 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 3840 4864 := by
  have h : (inwardTerminalNumer 10 12 32 960 1216 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 10 12 32 960 1216 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 10 12 32 960 1216 16 128 2 198070406285660843983859875840 237684487542793012780631851008 3840 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode561 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 3840 4864 := by
  have h : (inwardTerminalNumer 12 13 32 960 1216 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 12 13 32 960 1216 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 12 13 32 960 1216 16 32 2 237684487542793012780631851008 257491528171359097179017838592 3840 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode559 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 3840 4864 :=
  inwardBox_splitP inwardNode560 inwardNode561

theorem inwardNode555 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 3200 4864 :=
  inwardBox_splitT inwardNode556 inwardNode559

theorem inwardNode564 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 3200 3840 := by
  have h : (inwardTerminalNumer 13 15 32 800 960 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 13 15 32 800 960 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 13 15 32 800 960 16 64 2 257491528171359097179017838592 297105609428491265975789813760 3200 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode565 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 3200 3840 := by
  have h : (inwardTerminalNumer 15 16 32 800 960 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 15 16 32 800 960 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 15 16 32 800 960 16 32 2 297105609428491265975789813760 316912650057057350374175801344 3200 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode563 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 3200 3840 :=
  inwardBox_splitP inwardNode564 inwardNode565

theorem inwardNode567 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 3840 4864 := by
  have h : (inwardTerminalNumer 13 15 32 960 1216 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 13 15 32 960 1216 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 13 15 32 960 1216 16 128 2 257491528171359097179017838592 297105609428491265975789813760 3840 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode568 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 3840 4864 := by
  have h : (inwardTerminalNumer 15 16 32 960 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 15 16 32 960 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 15 16 32 960 1216 16 64 2 297105609428491265975789813760 316912650057057350374175801344 3840 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode566 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 3840 4864 :=
  inwardBox_splitP inwardNode567 inwardNode568

end SharpKL
