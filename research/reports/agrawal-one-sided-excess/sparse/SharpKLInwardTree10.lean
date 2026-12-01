import SharpKLInwardTree9

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode710 : InwardBoxCertified 158456325028528675187087900672 178263365657094759585473888256 7424 9216 := by
  have h : (inwardTerminalNumer 8 9 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 8 9 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 8 9 32 1856 2304 16 64 2 158456325028528675187087900672 178263365657094759585473888256 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode711 : InwardBoxCertified 178263365657094759585473888256 198070406285660843983859875840 7424 9216 := by
  have h : (inwardTerminalNumer 9 10 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 9 10 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 9 10 32 1856 2304 16 64 2 178263365657094759585473888256 198070406285660843983859875840 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode709 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 7424 9216 :=
  inwardBox_splitP inwardNode710 inwardNode711

theorem inwardNode713 : InwardBoxCertified 158456325028528675187087900672 178263365657094759585473888256 9216 11776 := by
  have h : (inwardTerminalNumer 8 9 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 8 9 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 8 9 32 2304 2944 16 64 2 158456325028528675187087900672 178263365657094759585473888256 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode714 : InwardBoxCertified 178263365657094759585473888256 198070406285660843983859875840 9216 11776 := by
  have h : (inwardTerminalNumer 9 10 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 9 10 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 9 10 32 2304 2944 16 64 2 178263365657094759585473888256 198070406285660843983859875840 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode712 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 9216 11776 :=
  inwardBox_splitP inwardNode713 inwardNode714

theorem inwardNode708 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 7424 11776 :=
  inwardBox_splitT inwardNode709 inwardNode712

theorem inwardNode700 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 7424 11776 :=
  inwardBox_splitP inwardNode701 inwardNode708

theorem inwardNode718 : InwardBoxCertified 118842243771396506390315925504 138649284399962590788701913088 11776 14336 := by
  have h : (inwardTerminalNumer 12 14 64 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 12 14 64 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 12 14 64 2944 3584 16 64 2 118842243771396506390315925504 138649284399962590788701913088 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode719 : InwardBoxCertified 138649284399962590788701913088 158456325028528675187087900672 11776 14336 := by
  have h : (inwardTerminalNumer 14 16 64 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 14 16 64 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 14 16 64 2944 3584 16 64 2 138649284399962590788701913088 158456325028528675187087900672 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode717 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 11776 14336 :=
  inwardBox_splitP inwardNode718 inwardNode719

theorem inwardNode721 : InwardBoxCertified 118842243771396506390315925504 138649284399962590788701913088 14336 18432 := by
  have h : (inwardTerminalNumer 12 14 64 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 12 14 64 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 12 14 64 3584 4608 16 128 2 118842243771396506390315925504 138649284399962590788701913088 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode722 : InwardBoxCertified 138649284399962590788701913088 158456325028528675187087900672 14336 18432 := by
  have h : (inwardTerminalNumer 14 16 64 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 14 16 64 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 14 16 64 3584 4608 16 128 2 138649284399962590788701913088 158456325028528675187087900672 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode720 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 14336 18432 :=
  inwardBox_splitP inwardNode721 inwardNode722

theorem inwardNode716 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 11776 18432 :=
  inwardBox_splitT inwardNode717 inwardNode720

theorem inwardNode725 : InwardBoxCertified 158456325028528675187087900672 178263365657094759585473888256 11776 14336 := by
  have h : (inwardTerminalNumer 8 9 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 8 9 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 8 9 32 2944 3584 16 64 2 158456325028528675187087900672 178263365657094759585473888256 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode726 : InwardBoxCertified 178263365657094759585473888256 198070406285660843983859875840 11776 14336 := by
  have h : (inwardTerminalNumer 9 10 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 9 10 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 9 10 32 2944 3584 16 64 2 178263365657094759585473888256 198070406285660843983859875840 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode724 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 11776 14336 :=
  inwardBox_splitP inwardNode725 inwardNode726

theorem inwardNode728 : InwardBoxCertified 158456325028528675187087900672 178263365657094759585473888256 14336 18432 := by
  have h : (inwardTerminalNumer 8 9 32 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 8 9 32 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 8 9 32 3584 4608 16 128 2 158456325028528675187087900672 178263365657094759585473888256 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode729 : InwardBoxCertified 178263365657094759585473888256 198070406285660843983859875840 14336 18432 := by
  have h : (inwardTerminalNumer 9 10 32 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 9 10 32 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 9 10 32 3584 4608 16 128 2 178263365657094759585473888256 198070406285660843983859875840 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode727 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 14336 18432 :=
  inwardBox_splitP inwardNode728 inwardNode729

theorem inwardNode723 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 11776 18432 :=
  inwardBox_splitT inwardNode724 inwardNode727

theorem inwardNode715 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 11776 18432 :=
  inwardBox_splitP inwardNode716 inwardNode723

theorem inwardNode699 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 7424 18432 :=
  inwardBox_splitT inwardNode700 inwardNode715

theorem inwardNode734 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 7424 9216 := by
  have h : (inwardTerminalNumer 10 11 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 10 11 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 10 11 32 1856 2304 16 64 2 198070406285660843983859875840 217877446914226928382245863424 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode735 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 7424 9216 := by
  have h : (inwardTerminalNumer 11 13 32 1856 2304 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 11 13 32 1856 2304 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 11 13 32 1856 2304 16 128 2 217877446914226928382245863424 257491528171359097179017838592 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode733 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 7424 9216 :=
  inwardBox_splitP inwardNode734 inwardNode735

theorem inwardNode737 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 9216 11776 := by
  have h : (inwardTerminalNumer 10 11 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch22 (inwardTerminalNumer 10 11 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch22_ok h
  exact @inwardBox_leaf 10 11 32 2304 2944 16 64 2 198070406285660843983859875840 217877446914226928382245863424 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode739 : InwardBoxCertified 217877446914226928382245863424 237684487542793012780631851008 9216 11776 := by
  have h : (inwardTerminalNumer 11 12 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 11 12 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 11 12 32 2304 2944 16 64 2 217877446914226928382245863424 237684487542793012780631851008 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode740 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 9216 11776 := by
  have h : (inwardTerminalNumer 12 13 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 12 13 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 12 13 32 2304 2944 16 64 2 237684487542793012780631851008 257491528171359097179017838592 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode738 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 9216 11776 :=
  inwardBox_splitP inwardNode739 inwardNode740

theorem inwardNode736 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 9216 11776 :=
  inwardBox_splitP inwardNode737 inwardNode738

theorem inwardNode732 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 7424 11776 :=
  inwardBox_splitT inwardNode733 inwardNode736

theorem inwardNode744 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 7424 9216 := by
  have h : (inwardTerminalNumer 13 14 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 13 14 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 13 14 32 1856 2304 16 64 2 257491528171359097179017838592 277298568799925181577403826176 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode745 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 7424 9216 := by
  have h : (inwardTerminalNumer 14 15 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 14 15 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 14 15 32 1856 2304 16 64 2 277298568799925181577403826176 297105609428491265975789813760 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode743 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 7424 9216 :=
  inwardBox_splitP inwardNode744 inwardNode745

theorem inwardNode746 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 7424 9216 := by
  have h : (inwardTerminalNumer 15 16 32 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 15 16 32 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 15 16 32 1856 2304 16 64 2 297105609428491265975789813760 316912650057057350374175801344 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode742 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 7424 9216 :=
  inwardBox_splitP inwardNode743 inwardNode746

theorem inwardNode749 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 9216 11776 := by
  have h : (inwardTerminalNumer 13 14 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 13 14 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 13 14 32 2304 2944 16 64 2 257491528171359097179017838592 277298568799925181577403826176 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode750 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 9216 11776 := by
  have h : (inwardTerminalNumer 14 15 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 14 15 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 14 15 32 2304 2944 16 64 2 277298568799925181577403826176 297105609428491265975789813760 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode748 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 9216 11776 :=
  inwardBox_splitP inwardNode749 inwardNode750

theorem inwardNode751 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 9216 11776 := by
  have h : (inwardTerminalNumer 15 16 32 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 15 16 32 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 15 16 32 2304 2944 16 64 2 297105609428491265975789813760 316912650057057350374175801344 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode747 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 9216 11776 :=
  inwardBox_splitP inwardNode748 inwardNode751

theorem inwardNode741 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 7424 11776 :=
  inwardBox_splitT inwardNode742 inwardNode747

theorem inwardNode731 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 7424 11776 :=
  inwardBox_splitP inwardNode732 inwardNode741

theorem inwardNode755 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 11776 14336 := by
  have h : (inwardTerminalNumer 10 11 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 10 11 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 10 11 32 2944 3584 16 64 2 198070406285660843983859875840 217877446914226928382245863424 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode757 : InwardBoxCertified 217877446914226928382245863424 237684487542793012780631851008 11776 14336 := by
  have h : (inwardTerminalNumer 11 12 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 11 12 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 11 12 32 2944 3584 16 64 2 217877446914226928382245863424 237684487542793012780631851008 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode758 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 11776 14336 := by
  have h : (inwardTerminalNumer 12 13 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 12 13 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 12 13 32 2944 3584 16 64 2 237684487542793012780631851008 257491528171359097179017838592 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode756 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 11776 14336 :=
  inwardBox_splitP inwardNode757 inwardNode758

theorem inwardNode754 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 11776 14336 :=
  inwardBox_splitP inwardNode755 inwardNode756

theorem inwardNode760 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 14336 18432 := by
  have h : (inwardTerminalNumer 10 11 32 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 10 11 32 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 10 11 32 3584 4608 16 128 2 198070406285660843983859875840 217877446914226928382245863424 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode762 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 14336 16384 := by
  have h : (inwardTerminalNumer 11 13 32 3584 4096 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 11 13 32 3584 4096 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 11 13 32 3584 4096 16 128 2 217877446914226928382245863424 257491528171359097179017838592 14336 16384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode763 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 16384 18432 := by
  have h : (inwardTerminalNumer 11 13 32 256 288 1 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 11 13 32 256 288 1 512 128 2) (inwardTerminalDen 128) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 11 13 32 256 288 1 128 2 217877446914226928382245863424 257491528171359097179017838592 16384 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode761 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 14336 18432 :=
  inwardBox_splitT inwardNode762 inwardNode763

theorem inwardNode759 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 14336 18432 :=
  inwardBox_splitP inwardNode760 inwardNode761

theorem inwardNode753 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 11776 18432 :=
  inwardBox_splitT inwardNode754 inwardNode759

theorem inwardNode767 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 11776 14336 := by
  have h : (inwardTerminalNumer 13 14 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 13 14 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 13 14 32 2944 3584 16 64 2 257491528171359097179017838592 277298568799925181577403826176 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode768 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 11776 14336 := by
  have h : (inwardTerminalNumer 14 15 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch23 (inwardTerminalNumer 14 15 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch23_ok h
  exact @inwardBox_leaf 14 15 32 2944 3584 16 64 2 277298568799925181577403826176 297105609428491265975789813760 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode766 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 11776 14336 :=
  inwardBox_splitP inwardNode767 inwardNode768

theorem inwardNode769 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 11776 14336 := by
  have h : (inwardTerminalNumer 15 16 32 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch24 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch24 (inwardTerminalNumer 15 16 32 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch24_ok h
  exact @inwardBox_leaf 15 16 32 2944 3584 16 64 2 297105609428491265975789813760 316912650057057350374175801344 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode765 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 11776 14336 :=
  inwardBox_splitP inwardNode766 inwardNode769

theorem inwardNode772 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 14336 16384 := by
  have h : (inwardTerminalNumer 13 15 32 3584 4096 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch24 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch24 (inwardTerminalNumer 13 15 32 3584 4096 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch24_ok h
  exact @inwardBox_leaf 13 15 32 3584 4096 16 128 2 257491528171359097179017838592 297105609428491265975789813760 14336 16384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode773 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 16384 18432 := by
  have h : (inwardTerminalNumer 13 15 32 256 288 1 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch24 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch24 (inwardTerminalNumer 13 15 32 256 288 1 512 128 2) (inwardTerminalDen 128) inwardLeafBatch24_ok h
  exact @inwardBox_leaf 13 15 32 256 288 1 128 2 257491528171359097179017838592 297105609428491265975789813760 16384 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode771 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 14336 18432 :=
  inwardBox_splitT inwardNode772 inwardNode773

theorem inwardNode774 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 14336 18432 := by
  have h : (inwardTerminalNumer 15 16 32 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch24 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch24 (inwardTerminalNumer 15 16 32 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch24_ok h
  exact @inwardBox_leaf 15 16 32 3584 4608 16 128 2 297105609428491265975789813760 316912650057057350374175801344 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode770 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 14336 18432 :=
  inwardBox_splitP inwardNode771 inwardNode774

theorem inwardNode764 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 11776 18432 :=
  inwardBox_splitT inwardNode765 inwardNode770

theorem inwardNode752 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 11776 18432 :=
  inwardBox_splitP inwardNode753 inwardNode764

theorem inwardNode730 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 7424 18432 :=
  inwardBox_splitT inwardNode731 inwardNode752

theorem inwardNode698 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 7424 18432 :=
  inwardBox_splitP inwardNode699 inwardNode730

end SharpKL
