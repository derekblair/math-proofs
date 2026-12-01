import SharpKLInwardOrderTree6

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode459 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 256 288 := by
  have h : (inwardOrderTerminalNumer 12 13 32 64 72 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 12 13 32 64 72 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 12 13 32 64 72 16 32 16 237684487542793012780631851008 257491528171359097179017838592 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode460 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 256 288 := by
  have h : (inwardOrderTerminalNumer 13 14 32 64 72 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 13 14 32 64 72 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 13 14 32 64 72 16 64 16 257491528171359097179017838592 277298568799925181577403826176 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode458 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 256 288 :=
  inwardOrderBox_splitP orderNode459 orderNode460

theorem orderNode450 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 216 288 :=
  inwardOrderBox_splitT orderNode451 orderNode458

theorem orderNode464 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 216 240 := by
  have h : (inwardOrderTerminalNumer 14 15 32 54 60 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 14 15 32 54 60 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 14 15 32 54 60 16 32 16 277298568799925181577403826176 297105609428491265975789813760 216 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode465 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 240 256 := by
  have h : (inwardOrderTerminalNumer 14 15 32 60 64 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 14 15 32 60 64 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 14 15 32 60 64 16 32 16 277298568799925181577403826176 297105609428491265975789813760 240 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode463 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 216 256 :=
  inwardOrderBox_splitT orderNode464 orderNode465

theorem orderNode467 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 216 240 := by
  have h : (inwardOrderTerminalNumer 15 16 32 54 60 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 15 16 32 54 60 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 15 16 32 54 60 16 32 16 297105609428491265975789813760 316912650057057350374175801344 216 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode468 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 240 256 := by
  have h : (inwardOrderTerminalNumer 15 16 32 60 64 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 15 16 32 60 64 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 15 16 32 60 64 16 32 16 297105609428491265975789813760 316912650057057350374175801344 240 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode466 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 216 256 :=
  inwardOrderBox_splitT orderNode467 orderNode468

theorem orderNode462 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 216 256 :=
  inwardOrderBox_splitP orderNode463 orderNode466

theorem orderNode470 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 256 288 := by
  have h : (inwardOrderTerminalNumer 14 15 32 64 72 16 1024 128 16, inwardTerminalDen 128) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 14 15 32 64 72 16 1024 128 16) (inwardTerminalDen 128) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 14 15 32 64 72 16 128 16 277298568799925181577403826176 297105609428491265975789813760 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode472 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 256 272 := by
  have h : (inwardOrderTerminalNumer 15 16 32 64 68 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 15 16 32 64 68 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 15 16 32 64 68 16 32 16 297105609428491265975789813760 316912650057057350374175801344 256 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode473 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 272 288 := by
  have h : (inwardOrderTerminalNumer 15 16 32 68 72 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 15 16 32 68 72 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 15 16 32 68 72 16 32 16 297105609428491265975789813760 316912650057057350374175801344 272 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode471 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 256 288 :=
  inwardOrderBox_splitT orderNode472 orderNode473

theorem orderNode469 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 256 288 :=
  inwardOrderBox_splitP orderNode470 orderNode471

theorem orderNode461 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 216 288 :=
  inwardOrderBox_splitT orderNode462 orderNode469

theorem orderNode449 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 216 288 :=
  inwardOrderBox_splitP orderNode450 orderNode461

theorem orderNode476 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 288 336 := by
  have h : (inwardOrderTerminalNumer 12 13 32 72 84 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 12 13 32 72 84 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 12 13 32 72 84 16 64 16 237684487542793012780631851008 257491528171359097179017838592 288 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode478 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 288 304 := by
  have h : (inwardOrderTerminalNumer 13 14 32 72 76 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 13 14 32 72 76 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 13 14 32 72 76 16 16 16 257491528171359097179017838592 277298568799925181577403826176 288 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode479 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 304 336 := by
  have h : (inwardOrderTerminalNumer 13 14 32 76 84 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 13 14 32 76 84 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 13 14 32 76 84 16 32 16 257491528171359097179017838592 277298568799925181577403826176 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode477 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 288 336 :=
  inwardOrderBox_splitT orderNode478 orderNode479

theorem orderNode475 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 288 336 :=
  inwardOrderBox_splitP orderNode476 orderNode477

theorem orderNode482 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 288 304 := by
  have h : (inwardOrderTerminalNumer 14 15 32 72 76 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 14 15 32 72 76 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 14 15 32 72 76 16 32 16 277298568799925181577403826176 297105609428491265975789813760 288 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode483 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 304 336 := by
  have h : (inwardOrderTerminalNumer 14 15 32 76 84 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 14 15 32 76 84 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 14 15 32 76 84 16 64 16 277298568799925181577403826176 297105609428491265975789813760 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode481 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 288 336 :=
  inwardOrderBox_splitT orderNode482 orderNode483

theorem orderNode485 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 288 304 := by
  have h : (inwardOrderTerminalNumer 15 16 32 72 76 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 15 16 32 72 76 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 15 16 32 72 76 16 32 16 297105609428491265975789813760 316912650057057350374175801344 288 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode486 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 304 336 := by
  have h : (inwardOrderTerminalNumer 15 16 32 76 84 16 1024 128 16, inwardTerminalDen 128) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 15 16 32 76 84 16 1024 128 16) (inwardTerminalDen 128) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 15 16 32 76 84 16 128 16 297105609428491265975789813760 316912650057057350374175801344 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode484 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 288 336 :=
  inwardOrderBox_splitT orderNode485 orderNode486

theorem orderNode480 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 288 336 :=
  inwardOrderBox_splitP orderNode481 orderNode484

theorem orderNode474 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 288 336 :=
  inwardOrderBox_splitP orderNode475 orderNode480

theorem orderNode448 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 216 336 :=
  inwardOrderBox_splitT orderNode449 orderNode474

theorem orderNode428 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 216 336 :=
  inwardOrderBox_splitP orderNode429 orderNode448

theorem orderNode380 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 60 336 :=
  inwardOrderBox_splitT orderNode381 orderNode428

theorem orderNode378 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 34 336 :=
  inwardOrderBox_splitT orderNode379 orderNode380

theorem orderNode376 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 16 336 :=
  inwardOrderBox_splitT orderNode377 orderNode378

theorem orderNode491 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 336 416 := by
  have h : (inwardOrderTerminalNumer 8 10 32 84 104 16 1024 128 8, inwardTerminalDen 128) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 8 10 32 84 104 16 1024 128 8) (inwardTerminalDen 128) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 8 10 32 84 104 16 128 8 158456325028528675187087900672 198070406285660843983859875840 336 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode493 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 336 368 := by
  have h : (inwardOrderTerminalNumer 10 12 32 84 92 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 10 12 32 84 92 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 10 12 32 84 92 16 32 16 198070406285660843983859875840 237684487542793012780631851008 336 368
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode494 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 368 416 := by
  have h : (inwardOrderTerminalNumer 10 12 32 92 104 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 10 12 32 92 104 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 10 12 32 92 104 16 32 8 198070406285660843983859875840 237684487542793012780631851008 368 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode492 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 336 416 :=
  inwardOrderBox_splitT orderNode493 orderNode494

theorem orderNode490 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 336 416 :=
  inwardOrderBox_splitP orderNode491 orderNode492

theorem orderNode496 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 416 512 := by
  have h : (inwardOrderTerminalNumer 8 10 32 104 128 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 8 10 32 104 128 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 8 10 32 104 128 16 64 8 158456325028528675187087900672 198070406285660843983859875840 416 512
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode498 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 416 464 := by
  have h : (inwardOrderTerminalNumer 10 12 32 104 116 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 10 12 32 104 116 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 10 12 32 104 116 16 32 8 198070406285660843983859875840 237684487542793012780631851008 416 464
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode499 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 464 512 := by
  have h : (inwardOrderTerminalNumer 10 12 32 116 128 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 10 12 32 116 128 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 10 12 32 116 128 16 32 8 198070406285660843983859875840 237684487542793012780631851008 464 512
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode497 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 416 512 :=
  inwardOrderBox_splitT orderNode498 orderNode499

theorem orderNode495 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 416 512 :=
  inwardOrderBox_splitP orderNode496 orderNode497

theorem orderNode489 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 336 512 :=
  inwardOrderBox_splitT orderNode490 orderNode495

theorem orderNode503 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 336 368 := by
  have h : (inwardOrderTerminalNumer 12 14 32 84 92 16 1024 128 16, inwardTerminalDen 128) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 12 14 32 84 92 16 1024 128 16) (inwardTerminalDen 128) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 12 14 32 84 92 16 128 16 237684487542793012780631851008 277298568799925181577403826176 336 368
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode505 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 368 416 := by
  have h : (inwardOrderTerminalNumer 12 13 32 92 104 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 12 13 32 92 104 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 12 13 32 92 104 16 32 16 237684487542793012780631851008 257491528171359097179017838592 368 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode506 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 368 416 := by
  have h : (inwardOrderTerminalNumer 13 14 32 92 104 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 13 14 32 92 104 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 13 14 32 92 104 16 32 16 257491528171359097179017838592 277298568799925181577403826176 368 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode504 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 368 416 :=
  inwardOrderBox_splitP orderNode505 orderNode506

theorem orderNode502 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 336 416 :=
  inwardOrderBox_splitT orderNode503 orderNode504

theorem orderNode509 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 336 368 := by
  have h : (inwardOrderTerminalNumer 14 15 32 84 92 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 14 15 32 84 92 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 14 15 32 84 92 16 32 16 277298568799925181577403826176 297105609428491265975789813760 336 368
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode510 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 336 368 := by
  have h : (inwardOrderTerminalNumer 15 16 32 84 92 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 15 16 32 84 92 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 15 16 32 84 92 16 64 16 297105609428491265975789813760 316912650057057350374175801344 336 368
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode508 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 336 368 :=
  inwardOrderBox_splitP orderNode509 orderNode510

theorem orderNode512 : InwardOrderBoxCertified 277298568799925181577403826176 297105609428491265975789813760 368 416 := by
  have h : (inwardOrderTerminalNumer 14 15 32 92 104 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 14 15 32 92 104 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 14 15 32 92 104 16 64 16 277298568799925181577403826176 297105609428491265975789813760 368 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode514 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 368 384 := by
  have h : (inwardOrderTerminalNumer 15 16 32 92 96 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch15 (inwardOrderTerminalNumer 15 16 32 92 96 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch15_ok h
  exact @inwardOrderBox_leaf 15 16 32 92 96 16 32 16 297105609428491265975789813760 316912650057057350374175801344 368 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode515 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 384 416 := by
  have h : (inwardOrderTerminalNumer 15 16 32 96 104 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 15 16 32 96 104 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 15 16 32 96 104 16 32 16 297105609428491265975789813760 316912650057057350374175801344 384 416
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode513 : InwardOrderBoxCertified 297105609428491265975789813760 316912650057057350374175801344 368 416 :=
  inwardOrderBox_splitT orderNode514 orderNode515

theorem orderNode511 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 368 416 :=
  inwardOrderBox_splitP orderNode512 orderNode513

theorem orderNode507 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 336 416 :=
  inwardOrderBox_splitT orderNode508 orderNode511

theorem orderNode501 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 336 416 :=
  inwardOrderBox_splitP orderNode502 orderNode507

theorem orderNode518 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 416 464 := by
  have h : (inwardOrderTerminalNumer 12 14 32 104 116 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 12 14 32 104 116 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 12 14 32 104 116 16 64 16 237684487542793012780631851008 277298568799925181577403826176 416 464
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode519 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 464 512 := by
  have h : (inwardOrderTerminalNumer 12 14 32 116 128 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch16 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch16 (inwardOrderTerminalNumer 12 14 32 116 128 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch16_ok h
  exact @inwardOrderBox_leaf 12 14 32 116 128 16 32 8 237684487542793012780631851008 277298568799925181577403826176 464 512
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
