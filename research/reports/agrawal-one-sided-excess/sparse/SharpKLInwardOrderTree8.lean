import SharpKLInwardOrderTree7

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode517 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 416 512 :=
  inwardOrderBox_splitT orderNode518 orderNode519

theorem orderNode522 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 416 464 := by
  have h : (inwardOrderTerminalNumer 14 15 32 104 116 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 14 15 32 104 116 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 14 15 32 104 116 16 32 16 277298568799925181577403826176 297105609428491265975789813760 416 464
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode523 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 416 464 := by
  have h : (inwardOrderTerminalNumer 15 16 32 104 116 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 15 16 32 104 116 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 15 16 32 104 116 16 64 16 297105609428491265975789813760 316912650057057350374175801344 416 464
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode521 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 416 464 :=
  inwardOrderBox_splitP orderNode522 orderNode523

theorem orderNode525 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 464 512 := by
  have h : (inwardOrderTerminalNumer 14 15 32 116 128 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 14 15 32 116 128 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 14 15 32 116 128 16 32 16 277298568799925181577403826176 297105609428491265975789813760 464 512
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode526 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 464 512 := by
  have h : (inwardOrderTerminalNumer 15 16 32 116 128 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 15 16 32 116 128 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 15 16 32 116 128 16 32 16 297105609428491265975789813760 316912650057057350374175801344 464 512
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode524 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 464 512 :=
  inwardOrderBox_splitP orderNode525 orderNode526

theorem orderNode520 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 416 512 :=
  inwardOrderBox_splitT orderNode521 orderNode524

theorem orderNode516 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 416 512 :=
  inwardOrderBox_splitP orderNode517 orderNode520

theorem orderNode500 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 336 512 :=
  inwardOrderBox_splitT orderNode501 orderNode516

theorem orderNode488 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 336 512 :=
  inwardOrderBox_splitP orderNode489 orderNode500

theorem orderNode531 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 512 608 := by
  have h : (inwardOrderTerminalNumer 8 10 32 128 152 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 8 10 32 128 152 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 8 10 32 128 152 16 32 4 158456325028528675187087900672 198070406285660843983859875840 512 608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode532 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 608 704 := by
  have h : (inwardOrderTerminalNumer 8 10 32 152 176 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 8 10 32 152 176 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 8 10 32 152 176 16 32 4 158456325028528675187087900672 198070406285660843983859875840 608 704
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode530 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 512 704 :=
  inwardOrderBox_splitT orderNode531 orderNode532

theorem orderNode534 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 512 608 := by
  have h : (inwardOrderTerminalNumer 10 12 32 128 152 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 10 12 32 128 152 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 10 12 32 128 152 16 64 8 198070406285660843983859875840 237684487542793012780631851008 512 608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode535 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 608 704 := by
  have h : (inwardOrderTerminalNumer 10 12 32 152 176 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 10 12 32 152 176 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 10 12 32 152 176 16 32 8 198070406285660843983859875840 237684487542793012780631851008 608 704
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode533 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 512 704 :=
  inwardOrderBox_splitT orderNode534 orderNode535

theorem orderNode529 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 512 704 :=
  inwardOrderBox_splitP orderNode530 orderNode533

theorem orderNode537 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 704 896 := by
  have h : (inwardOrderTerminalNumer 8 10 32 176 224 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 8 10 32 176 224 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 8 10 32 176 224 16 64 4 158456325028528675187087900672 198070406285660843983859875840 704 896
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode538 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 704 896 := by
  have h : (inwardOrderTerminalNumer 10 12 32 176 224 16 1024 128 4, inwardTerminalDen 128) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 10 12 32 176 224 16 1024 128 4) (inwardTerminalDen 128) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 10 12 32 176 224 16 128 4 198070406285660843983859875840 237684487542793012780631851008 704 896
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode536 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 704 896 :=
  inwardOrderBox_splitP orderNode537 orderNode538

theorem orderNode528 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 512 896 :=
  inwardOrderBox_splitT orderNode529 orderNode536

theorem orderNode542 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 512 608 := by
  have h : (inwardOrderTerminalNumer 12 14 32 128 152 16 1024 128 8, inwardTerminalDen 128) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 12 14 32 128 152 16 1024 128 8) (inwardTerminalDen 128) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 12 14 32 128 152 16 128 8 237684487542793012780631851008 277298568799925181577403826176 512 608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode543 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 608 704 := by
  have h : (inwardOrderTerminalNumer 12 14 32 152 176 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 12 14 32 152 176 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 12 14 32 152 176 16 64 8 237684487542793012780631851008 277298568799925181577403826176 608 704
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode541 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 512 704 :=
  inwardOrderBox_splitT orderNode542 orderNode543

theorem orderNode546 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 512 608 := by
  have h : (inwardOrderTerminalNumer 14 15 32 128 152 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 14 15 32 128 152 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 14 15 32 128 152 16 32 8 277298568799925181577403826176 297105609428491265975789813760 512 608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode547 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 512 608 := by
  have h : (inwardOrderTerminalNumer 15 16 32 128 152 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 15 16 32 128 152 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 15 16 32 128 152 16 64 16 297105609428491265975789813760 316912650057057350374175801344 512 608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode545 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 512 608 :=
  inwardOrderBox_splitP orderNode546 orderNode547

theorem orderNode548 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 608 704 := by
  have h : (inwardOrderTerminalNumer 14 16 32 152 176 16 1024 128 8, inwardTerminalDen 128) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 14 16 32 152 176 16 1024 128 8) (inwardTerminalDen 128) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 14 16 32 152 176 16 128 8 277298568799925181577403826176 316912650057057350374175801344 608 704
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode544 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 512 704 :=
  inwardOrderBox_splitT orderNode545 orderNode548

theorem orderNode540 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 512 704 :=
  inwardOrderBox_splitP orderNode541 orderNode544

theorem orderNode551 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 704 800 := by
  have h : (inwardOrderTerminalNumer 12 14 32 176 200 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 12 14 32 176 200 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 12 14 32 176 200 16 32 8 237684487542793012780631851008 277298568799925181577403826176 704 800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode552 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 800 896 := by
  have h : (inwardOrderTerminalNumer 12 14 32 200 224 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 12 14 32 200 224 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 12 14 32 200 224 16 32 8 237684487542793012780631851008 277298568799925181577403826176 800 896
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode550 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 704 896 :=
  inwardOrderBox_splitT orderNode551 orderNode552

theorem orderNode554 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 704 800 := by
  have h : (inwardOrderTerminalNumer 14 16 32 176 200 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 14 16 32 176 200 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 14 16 32 176 200 16 64 8 277298568799925181577403826176 316912650057057350374175801344 704 800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode555 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 800 896 := by
  have h : (inwardOrderTerminalNumer 14 16 32 200 224 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 14 16 32 200 224 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 14 16 32 200 224 16 32 8 277298568799925181577403826176 316912650057057350374175801344 800 896
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode553 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 704 896 :=
  inwardOrderBox_splitT orderNode554 orderNode555

theorem orderNode549 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 704 896 :=
  inwardOrderBox_splitP orderNode550 orderNode553

theorem orderNode539 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 512 896 :=
  inwardOrderBox_splitT orderNode540 orderNode549

theorem orderNode527 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 512 896 :=
  inwardOrderBox_splitP orderNode528 orderNode539

theorem orderNode487 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 336 896 :=
  inwardOrderBox_splitT orderNode488 orderNode527

theorem orderNode375 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 16 896 :=
  inwardOrderBox_splitT orderNode376 orderNode487

theorem orderNode561 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 896 1088 := by
  have h : (inwardOrderTerminalNumer 8 10 32 224 272 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 8 10 32 224 272 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 8 10 32 224 272 16 32 4 158456325028528675187087900672 198070406285660843983859875840 896 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode562 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1088 1216 := by
  have h : (inwardOrderTerminalNumer 8 10 32 272 304 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 8 10 32 272 304 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 8 10 32 272 304 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1088 1216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode560 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 896 1216 :=
  inwardOrderBox_splitT orderNode561 orderNode562

theorem orderNode564 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 896 1088 := by
  have h : (inwardOrderTerminalNumer 10 12 32 224 272 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 10 12 32 224 272 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 10 12 32 224 272 16 64 4 198070406285660843983859875840 237684487542793012780631851008 896 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode565 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1088 1216 := by
  have h : (inwardOrderTerminalNumer 10 12 32 272 304 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 10 12 32 272 304 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 10 12 32 272 304 16 32 4 198070406285660843983859875840 237684487542793012780631851008 1088 1216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode563 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 896 1216 :=
  inwardOrderBox_splitT orderNode564 orderNode565

theorem orderNode559 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 896 1216 :=
  inwardOrderBox_splitP orderNode560 orderNode563

theorem orderNode568 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1216 1472 := by
  have h : (inwardOrderTerminalNumer 8 10 32 304 368 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 8 10 32 304 368 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 8 10 32 304 368 16 64 2 158456325028528675187087900672 198070406285660843983859875840 1216 1472
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode569 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1472 1728 := by
  have h : (inwardOrderTerminalNumer 8 10 32 368 432 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 8 10 32 368 432 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 8 10 32 368 432 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1472 1728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode567 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1216 1728 :=
  inwardOrderBox_splitT orderNode568 orderNode569

theorem orderNode571 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1216 1472 := by
  have h : (inwardOrderTerminalNumer 10 12 32 304 368 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 10 12 32 304 368 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 10 12 32 304 368 16 64 4 198070406285660843983859875840 237684487542793012780631851008 1216 1472
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode572 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1472 1728 := by
  have h : (inwardOrderTerminalNumer 10 12 32 368 432 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 10 12 32 368 432 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 10 12 32 368 432 16 32 2 198070406285660843983859875840 237684487542793012780631851008 1472 1728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode570 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1216 1728 :=
  inwardOrderBox_splitT orderNode571 orderNode572

theorem orderNode566 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 1216 1728 :=
  inwardOrderBox_splitP orderNode567 orderNode570

theorem orderNode558 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 896 1728 :=
  inwardOrderBox_splitT orderNode559 orderNode566

theorem orderNode576 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 896 1088 := by
  have h : (inwardOrderTerminalNumer 12 14 32 224 272 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 12 14 32 224 272 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 12 14 32 224 272 16 64 4 237684487542793012780631851008 277298568799925181577403826176 896 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode577 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1088 1216 := by
  have h : (inwardOrderTerminalNumer 12 14 32 272 304 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch17 (inwardOrderTerminalNumer 12 14 32 272 304 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch17_ok h
  exact @inwardOrderBox_leaf 12 14 32 272 304 16 32 4 237684487542793012780631851008 277298568799925181577403826176 1088 1216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode575 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 896 1216 :=
  inwardOrderBox_splitT orderNode576 orderNode577

theorem orderNode579 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 896 1088 := by
  have h : (inwardOrderTerminalNumer 14 16 32 224 272 16 1024 128 8, inwardTerminalDen 128) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 14 16 32 224 272 16 1024 128 8) (inwardTerminalDen 128) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 14 16 32 224 272 16 128 8 277298568799925181577403826176 316912650057057350374175801344 896 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode580 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1088 1216 := by
  have h : (inwardOrderTerminalNumer 14 16 32 272 304 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 14 16 32 272 304 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 14 16 32 272 304 16 32 8 277298568799925181577403826176 316912650057057350374175801344 1088 1216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode578 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 896 1216 :=
  inwardOrderBox_splitT orderNode579 orderNode580

theorem orderNode574 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 896 1216 :=
  inwardOrderBox_splitP orderNode575 orderNode578

end SharpKL
