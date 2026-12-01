import SharpKLInwardOrderTree9

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode621 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 3456 7936 :=
  inwardOrderBox_splitT orderNode622 orderNode633

theorem orderNode647 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 3456 4096 := by
  have h : (inwardOrderTerminalNumer 12 14 32 864 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 12 14 32 864 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 12 14 32 864 1024 16 64 2 237684487542793012780631851008 277298568799925181577403826176 3456 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode649 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 4096 4608 := by
  have h : (inwardOrderTerminalNumer 12 14 32 1024 1152 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 12 14 32 1024 1152 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 12 14 32 1024 1152 16 64 2 237684487542793012780631851008 277298568799925181577403826176 4096 4608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode650 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 4608 5376 := by
  have h : (inwardOrderTerminalNumer 12 14 32 1152 1344 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 12 14 32 1152 1344 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 12 14 32 1152 1344 16 64 2 237684487542793012780631851008 277298568799925181577403826176 4608 5376
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode648 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 4096 5376 :=
  inwardOrderBox_splitT orderNode649 orderNode650

theorem orderNode646 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 3456 5376 :=
  inwardOrderBox_splitT orderNode647 orderNode648

theorem orderNode652 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 3456 4096 := by
  have h : (inwardOrderTerminalNumer 14 16 32 864 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 14 16 32 864 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 14 16 32 864 1024 16 64 2 277298568799925181577403826176 316912650057057350374175801344 3456 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode654 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 4096 4608 := by
  have h : (inwardOrderTerminalNumer 14 16 32 1024 1152 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 14 16 32 1024 1152 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 14 16 32 1024 1152 16 64 2 277298568799925181577403826176 316912650057057350374175801344 4096 4608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode655 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 4608 5376 := by
  have h : (inwardOrderTerminalNumer 14 16 32 1152 1344 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 14 16 32 1152 1344 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 14 16 32 1152 1344 16 64 2 277298568799925181577403826176 316912650057057350374175801344 4608 5376
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode653 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 4096 5376 :=
  inwardOrderBox_splitT orderNode654 orderNode655

theorem orderNode651 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 3456 5376 :=
  inwardOrderBox_splitT orderNode652 orderNode653

theorem orderNode645 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 3456 5376 :=
  inwardOrderBox_splitP orderNode646 orderNode651

theorem orderNode658 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 5376 6656 := by
  have h : (inwardOrderTerminalNumer 12 14 32 1344 1664 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 12 14 32 1344 1664 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 12 14 32 1344 1664 16 128 2 237684487542793012780631851008 277298568799925181577403826176 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode659 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 6656 7936 := by
  have h : (inwardOrderTerminalNumer 12 14 32 1664 1984 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 12 14 32 1664 1984 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 12 14 32 1664 1984 16 128 2 237684487542793012780631851008 277298568799925181577403826176 6656 7936
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode657 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 5376 7936 :=
  inwardOrderBox_splitT orderNode658 orderNode659

theorem orderNode662 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 5376 6656 := by
  have h : (inwardOrderTerminalNumer 14 15 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 14 15 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 14 15 32 1344 1664 16 64 2 277298568799925181577403826176 297105609428491265975789813760 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode663 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 5376 6656 := by
  have h : (inwardOrderTerminalNumer 15 16 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 15 16 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 15 16 32 1344 1664 16 64 2 297105609428491265975789813760 316912650057057350374175801344 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode661 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 5376 6656 :=
  inwardOrderBox_splitP orderNode662 orderNode663

theorem orderNode664 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 6656 7936 := by
  have h : (inwardOrderTerminalNumer 14 16 32 1664 1984 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 14 16 32 1664 1984 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 14 16 32 1664 1984 16 128 2 277298568799925181577403826176 316912650057057350374175801344 6656 7936
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode660 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 5376 7936 :=
  inwardOrderBox_splitT orderNode661 orderNode664

theorem orderNode656 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 5376 7936 :=
  inwardOrderBox_splitP orderNode657 orderNode660

theorem orderNode644 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 3456 7936 :=
  inwardOrderBox_splitT orderNode645 orderNode656

theorem orderNode620 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 3456 7936 :=
  inwardOrderBox_splitP orderNode621 orderNode644

theorem orderNode670 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 7936 10240 := by
  have h : (inwardOrderTerminalNumer 8 9 32 1984 2560 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 8 9 32 1984 2560 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 8 9 32 1984 2560 16 128 2 158456325028528675187087900672 178263365657094759585473888256 7936 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode671 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 7936 10240 := by
  have h : (inwardOrderTerminalNumer 9 10 32 1984 2560 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 9 10 32 1984 2560 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 9 10 32 1984 2560 16 128 2 178263365657094759585473888256 198070406285660843983859875840 7936 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode669 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 7936 10240 :=
  inwardOrderBox_splitP orderNode670 orderNode671

theorem orderNode673 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 10240 12800 := by
  have h : (inwardOrderTerminalNumer 8 9 32 2560 3200 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 8 9 32 2560 3200 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 8 9 32 2560 3200 16 128 2 158456325028528675187087900672 178263365657094759585473888256 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode674 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 10240 12800 := by
  have h : (inwardOrderTerminalNumer 9 10 32 2560 3200 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 9 10 32 2560 3200 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 9 10 32 2560 3200 16 128 2 178263365657094759585473888256 198070406285660843983859875840 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode672 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 10240 12800 :=
  inwardOrderBox_splitP orderNode673 orderNode674

theorem orderNode668 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 7936 12800 :=
  inwardOrderBox_splitT orderNode669 orderNode672

theorem orderNode677 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 7936 10240 := by
  have h : (inwardOrderTerminalNumer 10 11 32 1984 2560 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 10 11 32 1984 2560 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 10 11 32 1984 2560 16 128 2 198070406285660843983859875840 217877446914226928382245863424 7936 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode678 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 7936 10240 := by
  have h : (inwardOrderTerminalNumer 11 12 32 1984 2560 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 11 12 32 1984 2560 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 11 12 32 1984 2560 16 128 2 217877446914226928382245863424 237684487542793012780631851008 7936 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode676 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 7936 10240 :=
  inwardOrderBox_splitP orderNode677 orderNode678

theorem orderNode680 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 10240 12800 := by
  have h : (inwardOrderTerminalNumer 10 11 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 10 11 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 10 11 32 2560 3200 16 64 2 198070406285660843983859875840 217877446914226928382245863424 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode681 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 10240 12800 := by
  have h : (inwardOrderTerminalNumer 11 12 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 11 12 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 11 12 32 2560 3200 16 64 2 217877446914226928382245863424 237684487542793012780631851008 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode679 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 10240 12800 :=
  inwardOrderBox_splitP orderNode680 orderNode681

theorem orderNode675 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 7936 12800 :=
  inwardOrderBox_splitT orderNode676 orderNode679

theorem orderNode667 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 7936 12800 :=
  inwardOrderBox_splitP orderNode668 orderNode675

theorem orderNode685 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 7936 9216 := by
  have h : (inwardOrderTerminalNumer 12 14 32 1984 2304 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 12 14 32 1984 2304 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 12 14 32 1984 2304 16 128 2 237684487542793012780631851008 277298568799925181577403826176 7936 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode686 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 9216 10240 := by
  have h : (inwardOrderTerminalNumer 12 14 32 2304 2560 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 12 14 32 2304 2560 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 12 14 32 2304 2560 16 64 2 237684487542793012780631851008 277298568799925181577403826176 9216 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode684 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 7936 10240 :=
  inwardOrderBox_splitT orderNode685 orderNode686

theorem orderNode688 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 7936 9216 := by
  have h : (inwardOrderTerminalNumer 14 16 32 1984 2304 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 14 16 32 1984 2304 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 14 16 32 1984 2304 16 128 2 277298568799925181577403826176 316912650057057350374175801344 7936 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode689 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 9216 10240 := by
  have h : (inwardOrderTerminalNumer 14 16 32 2304 2560 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 14 16 32 2304 2560 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 14 16 32 2304 2560 16 64 2 277298568799925181577403826176 316912650057057350374175801344 9216 10240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode687 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 7936 10240 :=
  inwardOrderBox_splitT orderNode688 orderNode689

theorem orderNode683 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 7936 10240 :=
  inwardOrderBox_splitP orderNode684 orderNode687

theorem orderNode692 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 10240 12800 := by
  have h : (inwardOrderTerminalNumer 12 13 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 12 13 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 12 13 32 2560 3200 16 64 2 237684487542793012780631851008 257491528171359097179017838592 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode693 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 10240 12800 := by
  have h : (inwardOrderTerminalNumer 13 14 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 13 14 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 13 14 32 2560 3200 16 64 2 257491528171359097179017838592 277298568799925181577403826176 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode691 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 10240 12800 :=
  inwardOrderBox_splitP orderNode692 orderNode693

theorem orderNode695 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 10240 12800 := by
  have h : (inwardOrderTerminalNumer 14 15 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 14 15 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 14 15 32 2560 3200 16 64 2 277298568799925181577403826176 297105609428491265975789813760 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode696 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 10240 12800 := by
  have h : (inwardOrderTerminalNumer 15 16 32 2560 3200 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 15 16 32 2560 3200 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 15 16 32 2560 3200 16 64 2 297105609428491265975789813760 316912650057057350374175801344 10240 12800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode694 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 10240 12800 :=
  inwardOrderBox_splitP orderNode695 orderNode696

theorem orderNode690 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 10240 12800 :=
  inwardOrderBox_splitP orderNode691 orderNode694

theorem orderNode682 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 7936 12800 :=
  inwardOrderBox_splitT orderNode683 orderNode690

theorem orderNode666 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 7936 12800 :=
  inwardOrderBox_splitP orderNode667 orderNode682

theorem orderNode702 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 12800 14848 := by
  have h : (inwardOrderTerminalNumer 8 9 32 3200 3712 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 8 9 32 3200 3712 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 8 9 32 3200 3712 16 64 2 158456325028528675187087900672 178263365657094759585473888256 12800 14848
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode703 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 12800 14848 := by
  have h : (inwardOrderTerminalNumer 9 10 32 3200 3712 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 9 10 32 3200 3712 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 9 10 32 3200 3712 16 64 2 178263365657094759585473888256 198070406285660843983859875840 12800 14848
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode701 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 12800 14848 :=
  inwardOrderBox_splitP orderNode702 orderNode703

theorem orderNode705 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 14848 17408 := by
  have h : (inwardOrderTerminalNumer 8 9 32 3712 4352 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch21 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch21 (inwardOrderTerminalNumer 8 9 32 3712 4352 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch21_ok h
  exact @inwardOrderBox_leaf 8 9 32 3712 4352 16 64 2 158456325028528675187087900672 178263365657094759585473888256 14848 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode706 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 14848 17408 := by
  have h : (inwardOrderTerminalNumer 9 10 32 3712 4352 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 9 10 32 3712 4352 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 9 10 32 3712 4352 16 64 2 178263365657094759585473888256 198070406285660843983859875840 14848 17408
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode704 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 14848 17408 :=
  inwardOrderBox_splitP orderNode705 orderNode706

theorem orderNode700 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 12800 17408 :=
  inwardOrderBox_splitT orderNode701 orderNode704

theorem orderNode708 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 17408 20480 := by
  have h : (inwardOrderTerminalNumer 8 9 32 272 320 1 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 8 9 32 272 320 1 1024 128 2) (inwardTerminalDen 128) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 8 9 32 272 320 1 128 2 158456325028528675187087900672 178263365657094759585473888256 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode709 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 17408 20480 := by
  have h : (inwardOrderTerminalNumer 9 10 32 272 320 1 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch22 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch22 (inwardOrderTerminalNumer 9 10 32 272 320 1 1024 128 2) (inwardTerminalDen 128) orderLeafBatch22_ok h
  exact @inwardOrderBox_leaf 9 10 32 272 320 1 128 2 178263365657094759585473888256 198070406285660843983859875840 17408 20480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode707 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 17408 20480 :=
  inwardOrderBox_splitP orderNode708 orderNode709

end SharpKL
