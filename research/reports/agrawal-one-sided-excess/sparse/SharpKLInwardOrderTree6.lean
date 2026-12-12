import SharpKLInwardOrderTree5

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode395 : InwardOrderBoxCertified 198070406285660843983859875840 316912650057057350374175801344 104 116 := by
  have h : (inwardOrderTerminalNumer 10 16 32 26 29 16 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 10 16 32 26 29 16 1024 8 8) (inwardTerminalDen 8) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 10 16 32 26 29 16 8 8 198070406285660843983859875840 316912650057057350374175801344 104 116
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode398 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 116 152 := by
  have h : (inwardOrderTerminalNumer 10 11 32 29 38 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 10 11 32 29 38 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 10 11 32 29 38 16 32 16 198070406285660843983859875840 217877446914226928382245863424 116 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode399 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 152 176 := by
  have h : (inwardOrderTerminalNumer 10 11 32 38 44 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 10 11 32 38 44 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 10 11 32 38 44 16 16 16 198070406285660843983859875840 217877446914226928382245863424 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode397 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 116 176 :=
  inwardOrderBox_splitT orderNode398 orderNode399

theorem orderNode402 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 116 152 := by
  have h : (inwardOrderTerminalNumer 11 12 32 29 38 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 11 12 32 29 38 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 11 12 32 29 38 16 16 8 217877446914226928382245863424 237684487542793012780631851008 116 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode403 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 152 176 := by
  have h : (inwardOrderTerminalNumer 11 12 32 38 44 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 11 12 32 38 44 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 11 12 32 38 44 16 16 16 217877446914226928382245863424 237684487542793012780631851008 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode401 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 116 176 :=
  inwardOrderBox_splitT orderNode402 orderNode403

theorem orderNode405 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 116 152 := by
  have h : (inwardOrderTerminalNumer 12 16 32 29 38 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 12 16 32 29 38 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 12 16 32 29 38 16 16 8 237684487542793012780631851008 316912650057057350374175801344 116 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode407 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 152 176 := by
  have h : (inwardOrderTerminalNumer 12 14 32 38 44 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 12 14 32 38 44 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 12 14 32 38 44 16 32 16 237684487542793012780631851008 277298568799925181577403826176 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode408 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 152 176 := by
  have h : (inwardOrderTerminalNumer 14 16 32 38 44 16 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 14 16 32 38 44 16 1024 8 8) (inwardTerminalDen 8) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 14 16 32 38 44 16 8 8 277298568799925181577403826176 316912650057057350374175801344 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode406 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 152 176 :=
  inwardOrderBox_splitP orderNode407 orderNode408

theorem orderNode404 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 116 176 :=
  inwardOrderBox_splitT orderNode405 orderNode406

theorem orderNode400 : InwardOrderBoxCertified 217877446914226928382245863424 316912650057057350374175801344 116 176 :=
  inwardOrderBox_splitP orderNode401 orderNode404

theorem orderNode396 : InwardOrderBoxCertified 198070406285660843983859875840 316912650057057350374175801344 116 176 :=
  inwardOrderBox_splitP orderNode397 orderNode400

theorem orderNode394 : InwardOrderBoxCertified 198070406285660843983859875840 316912650057057350374175801344 104 176 :=
  inwardOrderBox_splitT orderNode395 orderNode396

theorem orderNode386 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 104 176 :=
  inwardOrderBox_splitP orderNode387 orderNode394

theorem orderNode412 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 176 192 := by
  have h : (inwardOrderTerminalNumer 8 10 32 44 48 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 8 10 32 44 48 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 8 10 32 44 48 16 32 16 158456325028528675187087900672 198070406285660843983859875840 176 192
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode413 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 192 216 := by
  have h : (inwardOrderTerminalNumer 8 10 32 48 54 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 8 10 32 48 54 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 8 10 32 48 54 16 64 16 158456325028528675187087900672 198070406285660843983859875840 192 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode411 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 176 216 :=
  inwardOrderBox_splitT orderNode412 orderNode413

theorem orderNode416 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 176 200 := by
  have h : (inwardOrderTerminalNumer 10 11 32 44 50 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 10 11 32 44 50 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 10 11 32 44 50 16 32 16 198070406285660843983859875840 217877446914226928382245863424 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode417 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 176 200 := by
  have h : (inwardOrderTerminalNumer 11 12 32 44 50 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 11 12 32 44 50 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 11 12 32 44 50 16 32 16 217877446914226928382245863424 237684487542793012780631851008 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode415 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 176 200 :=
  inwardOrderBox_splitP orderNode416 orderNode417

theorem orderNode418 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 200 216 := by
  have h : (inwardOrderTerminalNumer 10 12 32 50 54 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 10 12 32 50 54 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 10 12 32 50 54 16 64 16 198070406285660843983859875840 237684487542793012780631851008 200 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode414 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 176 216 :=
  inwardOrderBox_splitT orderNode415 orderNode418

theorem orderNode410 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 176 216 :=
  inwardOrderBox_splitP orderNode411 orderNode414

theorem orderNode422 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 176 200 := by
  have h : (inwardOrderTerminalNumer 12 13 32 44 50 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 12 13 32 44 50 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 12 13 32 44 50 16 32 16 237684487542793012780631851008 257491528171359097179017838592 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode423 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 176 200 := by
  have h : (inwardOrderTerminalNumer 13 14 32 44 50 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 13 14 32 44 50 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 13 14 32 44 50 16 16 16 257491528171359097179017838592 277298568799925181577403826176 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode421 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 176 200 :=
  inwardOrderBox_splitP orderNode422 orderNode423

theorem orderNode424 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 200 216 := by
  have h : (inwardOrderTerminalNumer 12 14 32 50 54 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 12 14 32 50 54 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 12 14 32 50 54 16 64 16 237684487542793012780631851008 277298568799925181577403826176 200 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode420 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 176 216 :=
  inwardOrderBox_splitT orderNode421 orderNode424

theorem orderNode426 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 176 200 := by
  have h : (inwardOrderTerminalNumer 14 16 32 44 50 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 14 16 32 44 50 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 14 16 32 44 50 16 32 16 277298568799925181577403826176 316912650057057350374175801344 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode427 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 200 216 := by
  have h : (inwardOrderTerminalNumer 14 16 32 50 54 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 14 16 32 50 54 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 14 16 32 50 54 16 32 16 277298568799925181577403826176 316912650057057350374175801344 200 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode425 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 176 216 :=
  inwardOrderBox_splitT orderNode426 orderNode427

theorem orderNode419 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 176 216 :=
  inwardOrderBox_splitP orderNode420 orderNode425

theorem orderNode409 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 176 216 :=
  inwardOrderBox_splitP orderNode410 orderNode419

theorem orderNode385 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 104 216 :=
  inwardOrderBox_splitT orderNode386 orderNode409

theorem orderNode383 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 84 216 :=
  inwardOrderBox_splitT orderNode384 orderNode385

theorem orderNode381 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 60 216 :=
  inwardOrderBox_splitT orderNode382 orderNode383

theorem orderNode432 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 216 232 := by
  have h : (inwardOrderTerminalNumer 8 10 32 54 58 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 8 10 32 54 58 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 8 10 32 54 58 16 32 16 158456325028528675187087900672 198070406285660843983859875840 216 232
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode433 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 232 256 := by
  have h : (inwardOrderTerminalNumer 8 10 32 58 64 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 8 10 32 58 64 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 8 10 32 58 64 16 32 16 158456325028528675187087900672 198070406285660843983859875840 232 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode431 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 216 256 :=
  inwardOrderBox_splitT orderNode432 orderNode433

theorem orderNode435 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 216 232 := by
  have h : (inwardOrderTerminalNumer 10 12 32 54 58 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 10 12 32 54 58 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 10 12 32 54 58 16 64 16 198070406285660843983859875840 237684487542793012780631851008 216 232
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode436 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 232 256 := by
  have h : (inwardOrderTerminalNumer 10 12 32 58 64 16 1024 128 16, inwardTerminalDen 128) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 10 12 32 58 64 16 1024 128 16) (inwardTerminalDen 128) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 10 12 32 58 64 16 128 16 198070406285660843983859875840 237684487542793012780631851008 232 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode434 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 216 256 :=
  inwardOrderBox_splitT orderNode435 orderNode436

theorem orderNode430 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 216 256 :=
  inwardOrderBox_splitP orderNode431 orderNode434

theorem orderNode439 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 256 288 := by
  have h : (inwardOrderTerminalNumer 8 10 32 64 72 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 8 10 32 64 72 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 8 10 32 64 72 16 32 16 158456325028528675187087900672 198070406285660843983859875840 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode440 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 288 336 := by
  have h : (inwardOrderTerminalNumer 8 10 32 72 84 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 8 10 32 72 84 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 8 10 32 72 84 16 64 8 158456325028528675187087900672 198070406285660843983859875840 288 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode438 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 256 336 :=
  inwardOrderBox_splitT orderNode439 orderNode440

theorem orderNode443 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 256 288 := by
  have h : (inwardOrderTerminalNumer 10 11 32 64 72 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 10 11 32 64 72 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 10 11 32 64 72 16 32 16 198070406285660843983859875840 217877446914226928382245863424 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode444 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 256 288 := by
  have h : (inwardOrderTerminalNumer 11 12 32 64 72 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 11 12 32 64 72 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 11 12 32 64 72 16 32 16 217877446914226928382245863424 237684487542793012780631851008 256 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode442 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 256 288 :=
  inwardOrderBox_splitP orderNode443 orderNode444

theorem orderNode446 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 288 336 := by
  have h : (inwardOrderTerminalNumer 10 11 32 72 84 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 10 11 32 72 84 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 10 11 32 72 84 16 32 16 198070406285660843983859875840 217877446914226928382245863424 288 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode447 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 288 336 := by
  have h : (inwardOrderTerminalNumer 11 12 32 72 84 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 11 12 32 72 84 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 11 12 32 72 84 16 32 16 217877446914226928382245863424 237684487542793012780631851008 288 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode445 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 288 336 :=
  inwardOrderBox_splitP orderNode446 orderNode447

theorem orderNode441 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 256 336 :=
  inwardOrderBox_splitT orderNode442 orderNode445

theorem orderNode437 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 256 336 :=
  inwardOrderBox_splitP orderNode438 orderNode441

theorem orderNode429 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 216 336 :=
  inwardOrderBox_splitT orderNode430 orderNode437

theorem orderNode453 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 216 232 := by
  have h : (inwardOrderTerminalNumer 12 13 32 54 58 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch13 (inwardOrderTerminalNumer 12 13 32 54 58 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch13_ok h
  exact @inwardOrderBox_leaf 12 13 32 54 58 16 16 16 237684487542793012780631851008 257491528171359097179017838592 216 232
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode454 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 232 256 := by
  have h : (inwardOrderTerminalNumer 12 13 32 58 64 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 12 13 32 58 64 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 12 13 32 58 64 16 32 16 237684487542793012780631851008 257491528171359097179017838592 232 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode452 : InwardOrderBoxCertified 237684487542793012780631851008 257491528171359097179017838592 216 256 :=
  inwardOrderBox_splitT orderNode453 orderNode454

theorem orderNode456 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 216 240 := by
  have h : (inwardOrderTerminalNumer 13 14 32 54 60 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 13 14 32 54 60 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 13 14 32 54 60 16 32 16 257491528171359097179017838592 277298568799925181577403826176 216 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode457 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 240 256 := by
  have h : (inwardOrderTerminalNumer 13 14 32 60 64 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch14 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch14 (inwardOrderTerminalNumer 13 14 32 60 64 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch14_ok h
  exact @inwardOrderBox_leaf 13 14 32 60 64 16 32 16 257491528171359097179017838592 277298568799925181577403826176 240 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode455 : InwardOrderBoxCertified 257491528171359097179017838592 277298568799925181577403826176 216 256 :=
  inwardOrderBox_splitT orderNode456 orderNode457

theorem orderNode451 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 216 256 :=
  inwardOrderBox_splitP orderNode452 orderNode455

end SharpKL
