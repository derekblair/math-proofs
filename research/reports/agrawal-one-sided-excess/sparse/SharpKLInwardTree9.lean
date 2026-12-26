import SharpKLInwardTree8

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode637 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 7424 11776 :=
  inwardBox_splitT inwardNode638 inwardNode639

theorem inwardNode633 : InwardBoxCertified 11141460353568422474092118016 24758800785707605497982484480 7424 11776 :=
  inwardBox_splitP inwardNode634 inwardNode637

theorem inwardNode642 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 11776 14336 := by
  have h : (inwardTerminalNumer 9 13 512 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 9 13 512 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 9 13 512 2944 3584 16 64 2 11141460353568422474092118016 16093220510709943573688614912 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode643 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 14336 18432 := by
  have h : (inwardTerminalNumer 9 13 512 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 9 13 512 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 9 13 512 3584 4608 16 128 2 11141460353568422474092118016 16093220510709943573688614912 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode641 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 11776 18432 :=
  inwardBox_splitT inwardNode642 inwardNode643

theorem inwardNode645 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 11776 14336 := by
  have h : (inwardTerminalNumer 13 20 512 2944 3584 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 13 20 512 2944 3584 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 13 20 512 2944 3584 16 128 2 16093220510709943573688614912 24758800785707605497982484480 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode647 : InwardBoxCertified 16093220510709943573688614912 19807040628566084398385987584 14336 18432 := by
  have h : (inwardTerminalNumer 13 16 512 3584 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 13 16 512 3584 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 13 16 512 3584 4608 16 64 2 16093220510709943573688614912 19807040628566084398385987584 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode648 : InwardBoxCertified 19807040628566084398385987584 24758800785707605497982484480 14336 18432 := by
  have h : (inwardTerminalNumer 8 10 256 3584 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 8 10 256 3584 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 8 10 256 3584 4608 16 64 2 19807040628566084398385987584 24758800785707605497982484480 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode646 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 14336 18432 :=
  inwardBox_splitP inwardNode647 inwardNode648

theorem inwardNode644 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 11776 18432 :=
  inwardBox_splitT inwardNode645 inwardNode646

theorem inwardNode640 : InwardBoxCertified 11141460353568422474092118016 24758800785707605497982484480 11776 18432 :=
  inwardBox_splitP inwardNode641 inwardNode644

theorem inwardNode632 : InwardBoxCertified 11141460353568422474092118016 24758800785707605497982484480 7424 18432 :=
  inwardBox_splitT inwardNode633 inwardNode640

theorem inwardNode618 : InwardBoxCertified 4951760157141521099596496896 24758800785707605497982484480 7424 18432 :=
  inwardBox_splitP inwardNode619 inwardNode632

theorem inwardNode653 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 7424 9216 := by
  have h : (inwardTerminalNumer 10 16 256 1856 2304 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 10 16 256 1856 2304 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 10 16 256 1856 2304 16 128 2 24758800785707605497982484480 39614081257132168796771975168 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode655 : InwardBoxCertified 24758800785707605497982484480 32186441021419887147377229824 9216 11776 := by
  have h : (inwardTerminalNumer 10 13 256 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 10 13 256 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 10 13 256 2304 2944 16 64 2 24758800785707605497982484480 32186441021419887147377229824 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode656 : InwardBoxCertified 32186441021419887147377229824 39614081257132168796771975168 9216 11776 := by
  have h : (inwardTerminalNumer 13 16 256 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 13 16 256 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 13 16 256 2304 2944 16 64 2 32186441021419887147377229824 39614081257132168796771975168 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode654 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 9216 11776 :=
  inwardBox_splitP inwardNode655 inwardNode656

theorem inwardNode652 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 7424 11776 :=
  inwardBox_splitT inwardNode653 inwardNode654

theorem inwardNode658 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 7424 9216 := by
  have h : (inwardTerminalNumer 8 11 128 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 8 11 128 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 8 11 128 1856 2304 16 64 2 39614081257132168796771975168 54469361728556732095561465856 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode659 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 9216 11776 := by
  have h : (inwardTerminalNumer 8 11 128 2304 2944 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 8 11 128 2304 2944 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 8 11 128 2304 2944 16 128 2 39614081257132168796771975168 54469361728556732095561465856 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode657 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 7424 11776 :=
  inwardBox_splitT inwardNode658 inwardNode659

theorem inwardNode651 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 7424 11776 :=
  inwardBox_splitP inwardNode652 inwardNode657

theorem inwardNode663 : InwardBoxCertified 24758800785707605497982484480 32186441021419887147377229824 11776 14336 := by
  have h : (inwardTerminalNumer 10 13 256 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 10 13 256 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 10 13 256 2944 3584 16 64 2 24758800785707605497982484480 32186441021419887147377229824 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode664 : InwardBoxCertified 32186441021419887147377229824 39614081257132168796771975168 11776 14336 := by
  have h : (inwardTerminalNumer 13 16 256 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 13 16 256 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 13 16 256 2944 3584 16 64 2 32186441021419887147377229824 39614081257132168796771975168 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode662 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 11776 14336 :=
  inwardBox_splitP inwardNode663 inwardNode664

theorem inwardNode666 : InwardBoxCertified 24758800785707605497982484480 32186441021419887147377229824 14336 18432 := by
  have h : (inwardTerminalNumer 10 13 256 3584 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 10 13 256 3584 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 10 13 256 3584 4608 16 64 2 24758800785707605497982484480 32186441021419887147377229824 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode667 : InwardBoxCertified 32186441021419887147377229824 39614081257132168796771975168 14336 18432 := by
  have h : (inwardTerminalNumer 13 16 256 3584 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 13 16 256 3584 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 13 16 256 3584 4608 16 64 2 32186441021419887147377229824 39614081257132168796771975168 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode665 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 14336 18432 :=
  inwardBox_splitP inwardNode666 inwardNode667

theorem inwardNode661 : InwardBoxCertified 24758800785707605497982484480 39614081257132168796771975168 11776 18432 :=
  inwardBox_splitT inwardNode662 inwardNode665

theorem inwardNode669 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 11776 14336 := by
  have h : (inwardTerminalNumer 8 11 128 2944 3584 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 8 11 128 2944 3584 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 8 11 128 2944 3584 16 128 2 39614081257132168796771975168 54469361728556732095561465856 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode670 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 14336 18432 := by
  have h : (inwardTerminalNumer 8 11 128 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 8 11 128 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 8 11 128 3584 4608 16 128 2 39614081257132168796771975168 54469361728556732095561465856 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode668 : InwardBoxCertified 39614081257132168796771975168 54469361728556732095561465856 11776 18432 :=
  inwardBox_splitT inwardNode669 inwardNode670

theorem inwardNode660 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 11776 18432 :=
  inwardBox_splitP inwardNode661 inwardNode668

theorem inwardNode650 : InwardBoxCertified 24758800785707605497982484480 54469361728556732095561465856 7424 18432 :=
  inwardBox_splitT inwardNode651 inwardNode660

theorem inwardNode675 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 7424 9216 := by
  have h : (inwardTerminalNumer 11 14 128 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch20 (inwardTerminalNumer 11 14 128 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch20_ok h
  exact @inwardBox_leaf 11 14 128 1856 2304 16 64 2 54469361728556732095561465856 69324642199981295394350956544 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode676 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 7424 9216 := by
  have h : (inwardTerminalNumer 14 18 128 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 14 18 128 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 14 18 128 1856 2304 16 64 2 69324642199981295394350956544 89131682828547379792736944128 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode674 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 7424 9216 :=
  inwardBox_splitP inwardNode675 inwardNode676

theorem inwardNode678 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 9216 11776 := by
  have h : (inwardTerminalNumer 11 14 128 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 11 14 128 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 11 14 128 2304 2944 16 64 2 54469361728556732095561465856 69324642199981295394350956544 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode679 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 9216 11776 := by
  have h : (inwardTerminalNumer 14 18 128 2304 2944 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 14 18 128 2304 2944 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 14 18 128 2304 2944 16 128 2 69324642199981295394350956544 89131682828547379792736944128 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode677 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 9216 11776 :=
  inwardBox_splitP inwardNode678 inwardNode679

theorem inwardNode673 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 7424 11776 :=
  inwardBox_splitT inwardNode674 inwardNode677

theorem inwardNode681 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 7424 9216 := by
  have h : (inwardTerminalNumer 9 12 64 1856 2304 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 9 12 64 1856 2304 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 9 12 64 1856 2304 16 128 2 89131682828547379792736944128 118842243771396506390315925504 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode683 : InwardBoxCertified 89131682828547379792736944128 99035203142830421991929937920 9216 11776 := by
  have h : (inwardTerminalNumer 9 10 64 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 9 10 64 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 9 10 64 2304 2944 16 64 2 89131682828547379792736944128 99035203142830421991929937920 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode684 : InwardBoxCertified 99035203142830421991929937920 118842243771396506390315925504 9216 11776 := by
  have h : (inwardTerminalNumer 10 12 64 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 10 12 64 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 10 12 64 2304 2944 16 64 2 99035203142830421991929937920 118842243771396506390315925504 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode682 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 9216 11776 :=
  inwardBox_splitP inwardNode683 inwardNode684

theorem inwardNode680 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 7424 11776 :=
  inwardBox_splitT inwardNode681 inwardNode682

theorem inwardNode672 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 7424 11776 :=
  inwardBox_splitP inwardNode673 inwardNode680

theorem inwardNode688 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 11776 14336 := by
  have h : (inwardTerminalNumer 11 14 128 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 11 14 128 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 11 14 128 2944 3584 16 64 2 54469361728556732095561465856 69324642199981295394350956544 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode689 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 14336 18432 := by
  have h : (inwardTerminalNumer 11 14 128 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 11 14 128 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 11 14 128 3584 4608 16 128 2 54469361728556732095561465856 69324642199981295394350956544 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode687 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 11776 18432 :=
  inwardBox_splitT inwardNode688 inwardNode689

theorem inwardNode691 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 11776 14336 := by
  have h : (inwardTerminalNumer 14 18 128 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 14 18 128 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 14 18 128 2944 3584 16 64 2 69324642199981295394350956544 89131682828547379792736944128 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode692 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 14336 18432 := by
  have h : (inwardTerminalNumer 14 18 128 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 14 18 128 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 14 18 128 3584 4608 16 128 2 69324642199981295394350956544 89131682828547379792736944128 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode690 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 11776 18432 :=
  inwardBox_splitT inwardNode691 inwardNode692

theorem inwardNode686 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 11776 18432 :=
  inwardBox_splitP inwardNode687 inwardNode690

theorem inwardNode694 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 11776 14336 := by
  have h : (inwardTerminalNumer 9 12 64 2944 3584 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 9 12 64 2944 3584 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 9 12 64 2944 3584 16 128 2 89131682828547379792736944128 118842243771396506390315925504 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode696 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 14336 16384 := by
  have h : (inwardTerminalNumer 9 12 64 3584 4096 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 9 12 64 3584 4096 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 9 12 64 3584 4096 16 128 2 89131682828547379792736944128 118842243771396506390315925504 14336 16384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode697 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 16384 18432 := by
  have h : (inwardTerminalNumer 9 12 64 256 288 1 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 9 12 64 256 288 1 512 128 2) (inwardTerminalDen 128) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 9 12 64 256 288 1 128 2 89131682828547379792736944128 118842243771396506390315925504 16384 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode695 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 14336 18432 :=
  inwardBox_splitT inwardNode696 inwardNode697

theorem inwardNode693 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 11776 18432 :=
  inwardBox_splitT inwardNode694 inwardNode695

theorem inwardNode685 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 11776 18432 :=
  inwardBox_splitP inwardNode686 inwardNode693

theorem inwardNode671 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 7424 18432 :=
  inwardBox_splitT inwardNode672 inwardNode685

theorem inwardNode649 : InwardBoxCertified 24758800785707605497982484480 118842243771396506390315925504 7424 18432 :=
  inwardBox_splitP inwardNode650 inwardNode671

theorem inwardNode617 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 7424 18432 :=
  inwardBox_splitP inwardNode618 inwardNode649

theorem inwardNode703 : InwardBoxCertified 118842243771396506390315925504 138649284399962590788701913088 7424 9216 := by
  have h : (inwardTerminalNumer 12 14 64 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 12 14 64 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 12 14 64 1856 2304 16 64 2 118842243771396506390315925504 138649284399962590788701913088 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode704 : InwardBoxCertified 138649284399962590788701913088 158456325028528675187087900672 7424 9216 := by
  have h : (inwardTerminalNumer 14 16 64 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 14 16 64 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 14 16 64 1856 2304 16 64 2 138649284399962590788701913088 158456325028528675187087900672 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode702 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 7424 9216 :=
  inwardBox_splitP inwardNode703 inwardNode704

theorem inwardNode706 : InwardBoxCertified 118842243771396506390315925504 138649284399962590788701913088 9216 11776 := by
  have h : (inwardTerminalNumer 12 14 64 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch21 (inwardTerminalNumer 12 14 64 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch21_ok h
  exact @inwardBox_leaf 12 14 64 2304 2944 16 64 2 118842243771396506390315925504 138649284399962590788701913088 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode707 : InwardBoxCertified 138649284399962590788701913088 158456325028528675187087900672 9216 11776 := by
  have h : (inwardTerminalNumer 14 16 64 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 14 16 64 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 14 16 64 2304 2944 16 64 2 138649284399962590788701913088 158456325028528675187087900672 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode705 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 9216 11776 :=
  inwardBox_splitP inwardNode706 inwardNode707

theorem inwardNode701 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 7424 11776 :=
  inwardBox_splitT inwardNode702 inwardNode705

end SharpKL
