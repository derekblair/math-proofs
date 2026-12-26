import SharpKLInwardTree5

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode427 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 2176 3200 :=
  inwardBox_splitT inwardNode428 inwardNode429

theorem inwardNode431 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2176 2688 := by
  have h : (inwardTerminalNumer 8 10 32 544 672 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 8 10 32 544 672 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 8 10 32 544 672 16 64 2 158456325028528675187087900672 198070406285660843983859875840 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode432 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2688 3200 := by
  have h : (inwardTerminalNumer 8 10 32 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 8 10 32 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 8 10 32 672 800 16 64 2 158456325028528675187087900672 198070406285660843983859875840 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode430 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2176 3200 :=
  inwardBox_splitT inwardNode431 inwardNode432

theorem inwardNode426 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 2176 3200 :=
  inwardBox_splitP inwardNode427 inwardNode430

theorem inwardNode418 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 1600 3200 :=
  inwardBox_splitT inwardNode419 inwardNode426

theorem inwardNode436 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1600 1856 := by
  have h : (inwardTerminalNumer 10 13 32 400 464 16 512 128 4, inwardTerminalDen 128) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 10 13 32 400 464 16 512 128 4) (inwardTerminalDen 128) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 10 13 32 400 464 16 128 4 198070406285660843983859875840 257491528171359097179017838592 1600 1856
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode437 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1856 2176 := by
  have h : (inwardTerminalNumer 10 13 32 464 544 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 10 13 32 464 544 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 10 13 32 464 544 16 128 2 198070406285660843983859875840 257491528171359097179017838592 1856 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode435 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1600 2176 :=
  inwardBox_splitT inwardNode436 inwardNode437

theorem inwardNode440 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 1600 1856 := by
  have h : (inwardTerminalNumer 13 15 32 400 464 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 13 15 32 400 464 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 13 15 32 400 464 16 32 4 257491528171359097179017838592 297105609428491265975789813760 1600 1856
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode441 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 1600 1856 := by
  have h : (inwardTerminalNumer 15 16 32 400 464 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 15 16 32 400 464 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 15 16 32 400 464 16 32 4 297105609428491265975789813760 316912650057057350374175801344 1600 1856
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode439 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1600 1856 :=
  inwardBox_splitP inwardNode440 inwardNode441

theorem inwardNode443 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 1856 2176 := by
  have h : (inwardTerminalNumer 13 15 32 464 544 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 13 15 32 464 544 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 13 15 32 464 544 16 64 4 257491528171359097179017838592 297105609428491265975789813760 1856 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode444 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 1856 2176 := by
  have h : (inwardTerminalNumer 15 16 32 464 544 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 15 16 32 464 544 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 15 16 32 464 544 16 32 4 297105609428491265975789813760 316912650057057350374175801344 1856 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode442 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1856 2176 :=
  inwardBox_splitP inwardNode443 inwardNode444

theorem inwardNode438 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1600 2176 :=
  inwardBox_splitT inwardNode439 inwardNode442

theorem inwardNode434 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 1600 2176 :=
  inwardBox_splitP inwardNode435 inwardNode438

theorem inwardNode448 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 2176 2688 := by
  have h : (inwardTerminalNumer 10 12 32 544 672 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 10 12 32 544 672 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 10 12 32 544 672 16 64 2 198070406285660843983859875840 237684487542793012780631851008 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode449 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 2176 2688 := by
  have h : (inwardTerminalNumer 12 13 32 544 672 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 12 13 32 544 672 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 12 13 32 544 672 16 32 2 237684487542793012780631851008 257491528171359097179017838592 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode447 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 2176 2688 :=
  inwardBox_splitP inwardNode448 inwardNode449

theorem inwardNode451 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 2688 3200 := by
  have h : (inwardTerminalNumer 10 12 32 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 10 12 32 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 10 12 32 672 800 16 64 2 198070406285660843983859875840 237684487542793012780631851008 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode452 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 2688 3200 := by
  have h : (inwardTerminalNumer 12 13 32 672 800 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 12 13 32 672 800 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 12 13 32 672 800 16 32 2 237684487542793012780631851008 257491528171359097179017838592 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode450 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 2688 3200 :=
  inwardBox_splitP inwardNode451 inwardNode452

theorem inwardNode446 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 2176 3200 :=
  inwardBox_splitT inwardNode447 inwardNode450

theorem inwardNode455 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 2176 2688 := by
  have h : (inwardTerminalNumer 13 15 32 544 672 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 13 15 32 544 672 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 13 15 32 544 672 16 64 4 257491528171359097179017838592 297105609428491265975789813760 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode456 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 2176 2688 := by
  have h : (inwardTerminalNumer 15 16 32 544 672 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 15 16 32 544 672 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 15 16 32 544 672 16 32 4 297105609428491265975789813760 316912650057057350374175801344 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode454 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 2176 2688 :=
  inwardBox_splitP inwardNode455 inwardNode456

theorem inwardNode458 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 2688 3200 := by
  have h : (inwardTerminalNumer 13 15 32 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 13 15 32 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 13 15 32 672 800 16 64 2 257491528171359097179017838592 297105609428491265975789813760 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode459 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 2688 3200 := by
  have h : (inwardTerminalNumer 15 16 32 672 800 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 15 16 32 672 800 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 15 16 32 672 800 16 32 4 297105609428491265975789813760 316912650057057350374175801344 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode457 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 2688 3200 :=
  inwardBox_splitP inwardNode458 inwardNode459

theorem inwardNode453 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 2176 3200 :=
  inwardBox_splitT inwardNode454 inwardNode457

theorem inwardNode445 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 2176 3200 :=
  inwardBox_splitP inwardNode446 inwardNode453

theorem inwardNode433 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 1600 3200 :=
  inwardBox_splitT inwardNode434 inwardNode445

theorem inwardNode417 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 1600 3200 :=
  inwardBox_splitP inwardNode418 inwardNode433

theorem inwardNode385 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 1600 3200 :=
  inwardBox_splitP inwardNode386 inwardNode417

theorem inwardNode375 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 1600 3200 :=
  inwardBox_splitP inwardNode376 inwardNode385

theorem inwardNode373 : InwardBoxCertified 8 316912650057057350374175801344 1600 3200 :=
  inwardBox_splitP inwardNode374 inwardNode375

theorem inwardNode301 : InwardBoxCertified 8 316912650057057350374175801344 832 3200 :=
  inwardBox_splitT inwardNode302 inwardNode373

theorem inwardNode1 : InwardBoxCertified 8 316912650057057350374175801344 16 3200 :=
  inwardBox_splitT inwardNode2 inwardNode301

theorem inwardNode462 : InwardBoxCertified 8 23611832414348226068480 3200 7424 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 800 1856 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 800 1856 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 800 1856 16 8 2 8 23611832414348226068480 3200 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode466 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 3200 4864 := by
  have h : (inwardTerminalNumer 10 98304 268435456 800 1216 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 10 98304 268435456 800 1216 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 10 98304 268435456 800 1216 16 32 2 23611832414348226068480 232113757366008801543585792 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode467 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 4864 7424 := by
  have h : (inwardTerminalNumer 10 98304 268435456 1216 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 10 98304 268435456 1216 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 10 98304 268435456 1216 1856 16 64 2 23611832414348226068480 232113757366008801543585792 4864 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode465 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 3200 7424 :=
  inwardBox_splitT inwardNode466 inwardNode467

theorem inwardNode471 : InwardBoxCertified 232113757366008801543585792 1237940039285380274899124224 3200 4864 := by
  have h : (inwardTerminalNumer 12 64 32768 800 1216 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 12 64 32768 800 1216 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 12 64 32768 800 1216 16 32 2 232113757366008801543585792 1237940039285380274899124224 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode472 : InwardBoxCertified 1237940039285380274899124224 2321137573660088015435857920 3200 4864 := by
  have h : (inwardTerminalNumer 8 15 4096 800 1216 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 8 15 4096 800 1216 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 8 15 4096 800 1216 16 32 2 1237940039285380274899124224 2321137573660088015435857920 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode470 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 3200 4864 :=
  inwardBox_splitP inwardNode471 inwardNode472

theorem inwardNode473 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 3200 4864 := by
  have h : (inwardTerminalNumer 15 32 4096 800 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 15 32 4096 800 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 15 32 4096 800 1216 16 64 2 2321137573660088015435857920 4951760157141521099596496896 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode469 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 3200 4864 :=
  inwardBox_splitP inwardNode470 inwardNode473

theorem inwardNode476 : InwardBoxCertified 232113757366008801543585792 1237940039285380274899124224 4864 7424 := by
  have h : (inwardTerminalNumer 12 64 32768 1216 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 12 64 32768 1216 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 12 64 32768 1216 1856 16 64 2 232113757366008801543585792 1237940039285380274899124224 4864 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode477 : InwardBoxCertified 1237940039285380274899124224 2321137573660088015435857920 4864 7424 := by
  have h : (inwardTerminalNumer 8 15 4096 1216 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 8 15 4096 1216 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 8 15 4096 1216 1856 16 64 2 1237940039285380274899124224 2321137573660088015435857920 4864 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode475 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 4864 7424 :=
  inwardBox_splitP inwardNode476 inwardNode477

theorem inwardNode478 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 4864 7424 := by
  have h : (inwardTerminalNumer 15 32 4096 1216 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 15 32 4096 1216 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 15 32 4096 1216 1856 16 128 2 2321137573660088015435857920 4951760157141521099596496896 4864 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode474 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 4864 7424 :=
  inwardBox_splitP inwardNode475 inwardNode478

theorem inwardNode468 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 3200 7424 :=
  inwardBox_splitT inwardNode469 inwardNode474

theorem inwardNode464 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 3200 7424 :=
  inwardBox_splitP inwardNode465 inwardNode468

theorem inwardNode484 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 3200 4096 := by
  have h : (inwardTerminalNumer 8 18 1024 800 1024 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch14 (inwardTerminalNumer 8 18 1024 800 1024 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch14_ok h
  exact @inwardBox_leaf 8 18 1024 800 1024 16 64 2 4951760157141521099596496896 11141460353568422474092118016 3200 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode485 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 4096 4864 := by
  have h : (inwardTerminalNumer 8 18 1024 1024 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 18 1024 1024 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 18 1024 1024 1216 16 64 2 4951760157141521099596496896 11141460353568422474092118016 4096 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode483 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 3200 4864 :=
  inwardBox_splitT inwardNode484 inwardNode485

theorem inwardNode487 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 3200 4864 := by
  have h : (inwardTerminalNumer 9 13 512 800 1216 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 9 13 512 800 1216 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 9 13 512 800 1216 16 64 2 11141460353568422474092118016 16093220510709943573688614912 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode488 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 3200 4864 := by
  have h : (inwardTerminalNumer 13 20 512 800 1216 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 13 20 512 800 1216 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 13 20 512 800 1216 16 128 2 16093220510709943573688614912 24758800785707605497982484480 3200 4864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode486 : InwardBoxCertified 11141460353568422474092118016 24758800785707605497982484480 3200 4864 :=
  inwardBox_splitP inwardNode487 inwardNode488

theorem inwardNode482 : InwardBoxCertified 4951760157141521099596496896 24758800785707605497982484480 3200 4864 :=
  inwardBox_splitP inwardNode483 inwardNode486

theorem inwardNode491 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 4864 6144 := by
  have h : (inwardTerminalNumer 8 18 1024 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 18 1024 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 18 1024 1216 1536 16 64 2 4951760157141521099596496896 11141460353568422474092118016 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode492 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 6144 7424 := by
  have h : (inwardTerminalNumer 8 18 1024 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 8 18 1024 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 8 18 1024 1536 1856 16 64 2 4951760157141521099596496896 11141460353568422474092118016 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode490 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 4864 7424 :=
  inwardBox_splitT inwardNode491 inwardNode492

theorem inwardNode494 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 4864 7424 := by
  have h : (inwardTerminalNumer 9 13 512 1216 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 9 13 512 1216 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 9 13 512 1216 1856 16 128 2 11141460353568422474092118016 16093220510709943573688614912 4864 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode496 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 4864 6144 := by
  have h : (inwardTerminalNumer 13 20 512 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 13 20 512 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 13 20 512 1216 1536 16 64 2 16093220510709943573688614912 24758800785707605497982484480 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode497 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 6144 7424 := by
  have h : (inwardTerminalNumer 13 20 512 1536 1856 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch15 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch15 (inwardTerminalNumer 13 20 512 1536 1856 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch15_ok h
  exact @inwardBox_leaf 13 20 512 1536 1856 16 64 2 16093220510709943573688614912 24758800785707605497982484480 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode495 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 4864 7424 :=
  inwardBox_splitT inwardNode496 inwardNode497

theorem inwardNode493 : InwardBoxCertified 11141460353568422474092118016 24758800785707605497982484480 4864 7424 :=
  inwardBox_splitP inwardNode494 inwardNode495

end SharpKL
