import SharpKLInwardOrderTree10

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode699 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 12800 20480 :=
  inwardOrderBox_splitT orderNode700 orderNode707

theorem orderNode712 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 12800 15360 := by
  have h : (inwardOrderTerminalNumer 10 11 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 10 11 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 10 11 32 3200 3840 16 64 2 198070406285660843983859875840 217877446914226928382245863424 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode713 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 12800 15360 := by
  have h : (inwardOrderTerminalNumer 11 12 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 11 12 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 11 12 32 3200 3840 16 64 2 217877446914226928382245863424 237684487542793012780631851008 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode711 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 12800 15360 :=
  inwardOrderBox_splitP orderNode712 orderNode713

theorem orderNode716 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 15360 17408 := by
  have h : (inwardOrderTerminalNumer 10 11 32 3840 4352 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 10 11 32 3840 4352 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 10 11 32 3840 4352 16 64 2 198070406285660843983859875840 217877446914226928382245863424 15360 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode717 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 15360 17408 := by
  have h : (inwardOrderTerminalNumer 11 12 32 3840 4352 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 11 12 32 3840 4352 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 11 12 32 3840 4352 16 64 2 217877446914226928382245863424 237684487542793012780631851008 15360 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode715 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 15360 17408 :=
  inwardOrderBox_splitP orderNode716 orderNode717

theorem orderNode719 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 17408 20480 := by
  have h : (inwardOrderTerminalNumer 10 11 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 10 11 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 10 11 32 272 320 1 64 2 198070406285660843983859875840 217877446914226928382245863424 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode720 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 17408 20480 := by
  have h : (inwardOrderTerminalNumer 11 12 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 11 12 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 11 12 32 272 320 1 64 2 217877446914226928382245863424 237684487542793012780631851008 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode718 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 17408 20480 :=
  inwardOrderBox_splitP orderNode719 orderNode720

theorem orderNode714 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 15360 20480 :=
  inwardOrderBox_splitT orderNode715 orderNode718

theorem orderNode710 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 12800 20480 :=
  inwardOrderBox_splitT orderNode711 orderNode714

theorem orderNode698 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 12800 20480 :=
  inwardOrderBox_splitP orderNode699 orderNode710

theorem orderNode724 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 12800 15360 := by
  have h : (inwardOrderTerminalNumer 12 13 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 12 13 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 12 13 32 3200 3840 16 64 2 237684487542793012780631851008 257491528171359097179017838592 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode725 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 12800 15360 := by
  have h : (inwardOrderTerminalNumer 13 14 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 13 14 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 13 14 32 3200 3840 16 64 2 257491528171359097179017838592 277298568799925181577403826176 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode723 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 12800 15360 :=
  inwardOrderBox_splitP orderNode724 orderNode725

theorem orderNode727 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 15360 17408 := by
  have h : (inwardOrderTerminalNumer 12 14 32 3840 4352 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 12 14 32 3840 4352 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 12 14 32 3840 4352 16 128 2 237684487542793012780631851008 277298568799925181577403826176 15360 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode729 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 17408 20480 := by
  have h : (inwardOrderTerminalNumer 12 13 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 12 13 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 12 13 32 272 320 1 64 2 237684487542793012780631851008 257491528171359097179017838592 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode730 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 17408 20480 := by
  have h : (inwardOrderTerminalNumer 13 14 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 13 14 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 13 14 32 272 320 1 64 2 257491528171359097179017838592 277298568799925181577403826176 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode728 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 17408 20480 :=
  inwardOrderBox_splitP orderNode729 orderNode730

theorem orderNode726 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 15360 20480 :=
  inwardOrderBox_splitT orderNode727 orderNode728

theorem orderNode722 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 12800 20480 :=
  inwardOrderBox_splitT orderNode723 orderNode726

theorem orderNode733 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 12800 15360 := by
  have h : (inwardOrderTerminalNumer 14 15 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 14 15 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 14 15 32 3200 3840 16 64 2 277298568799925181577403826176 297105609428491265975789813760 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode734 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 12800 15360 := by
  have h : (inwardOrderTerminalNumer 15 16 32 3200 3840 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 15 16 32 3200 3840 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 15 16 32 3200 3840 16 64 2 297105609428491265975789813760 316912650057057350374175801344 12800 15360
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode732 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 12800 15360 :=
  inwardOrderBox_splitP orderNode733 orderNode734

theorem orderNode736 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 15360 17408 := by
  have h : (inwardOrderTerminalNumer 14 16 32 3840 4352 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch23 (inwardOrderTerminalNumer 14 16 32 3840 4352 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch23_ok h
  exact @inwardOrderBox_leaf 14 16 32 3840 4352 16 128 2 277298568799925181577403826176 316912650057057350374175801344 15360 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode738 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 17408 20480 := by
  have h : (inwardOrderTerminalNumer 14 15 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch23 (inwardOrderTerminalNumer 14 15 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch23_ok h
  exact @inwardOrderBox_leaf 14 15 32 272 320 1 64 2 277298568799925181577403826176 297105609428491265975789813760 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode739 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 17408 20480 := by
  have h : (inwardOrderTerminalNumer 15 16 32 272 320 1 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch23 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch23 (inwardOrderTerminalNumer 15 16 32 272 320 1 1024 64 2) (inwardTerminalDen 64) orderLeafBatch23_ok h
  exact @inwardOrderBox_leaf 15 16 32 272 320 1 64 2 297105609428491265975789813760 316912650057057350374175801344 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode737 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 17408 20480 :=
  inwardOrderBox_splitP orderNode738 orderNode739

theorem orderNode735 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 15360 20480 :=
  inwardOrderBox_splitT orderNode736 orderNode737

theorem orderNode731 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 12800 20480 :=
  inwardOrderBox_splitT orderNode732 orderNode735

theorem orderNode721 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 12800 20480 :=
  inwardOrderBox_splitP orderNode722 orderNode731

theorem orderNode697 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 12800 20480 :=
  inwardOrderBox_splitP orderNode698 orderNode721

theorem orderNode665 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 7936 20480 :=
  inwardOrderBox_splitT orderNode666 orderNode697

theorem orderNode619 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 3456 20480 :=
  inwardOrderBox_splitT orderNode620 orderNode665

theorem orderNode373 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 16 20480 :=
  inwardOrderBox_splitT orderNode374 orderNode619

end SharpKL
