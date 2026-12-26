import SharpKLInwardTree7

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode562 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 3200 4864 :=
  inwardBox_splitT inwardNode563 inwardNode566

theorem inwardNode554 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 3200 4864 :=
  inwardBox_splitP inwardNode555 inwardNode562

theorem inwardNode572 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 4864 6144 := by
  have h : (inwardTerminalNumer 10 12 32 1216 1536 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 10 12 32 1216 1536 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 10 12 32 1216 1536 16 128 2 198070406285660843983859875840 237684487542793012780631851008 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode573 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 4864 6144 := by
  have h : (inwardTerminalNumer 12 13 32 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 12 13 32 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 12 13 32 1216 1536 16 64 2 237684487542793012780631851008 257491528171359097179017838592 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode571 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 4864 6144 :=
  inwardBox_splitP inwardNode572 inwardNode573

theorem inwardNode575 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 6144 7424 := by
  have h : (inwardTerminalNumer 10 11 32 1536 1856 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 10 11 32 1536 1856 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 10 11 32 1536 1856 16 32 2 198070406285660843983859875840 217877446914226928382245863424 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode576 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 6144 7424 := by
  have h : (inwardTerminalNumer 11 13 32 1536 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch17 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch17 (inwardTerminalNumer 11 13 32 1536 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch17_ok h
  exact @inwardBox_leaf 11 13 32 1536 1856 16 128 2 217877446914226928382245863424 257491528171359097179017838592 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode574 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 6144 7424 :=
  inwardBox_splitP inwardNode575 inwardNode576

theorem inwardNode570 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 4864 7424 :=
  inwardBox_splitT inwardNode571 inwardNode574

theorem inwardNode580 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 4864 6144 := by
  have h : (inwardTerminalNumer 13 14 32 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 13 14 32 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 13 14 32 1216 1536 16 64 2 257491528171359097179017838592 277298568799925181577403826176 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode581 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 4864 6144 := by
  have h : (inwardTerminalNumer 14 15 32 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 14 15 32 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 14 15 32 1216 1536 16 64 2 277298568799925181577403826176 297105609428491265975789813760 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode579 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 4864 6144 :=
  inwardBox_splitP inwardNode580 inwardNode581

theorem inwardNode582 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 4864 6144 := by
  have h : (inwardTerminalNumer 15 16 32 1216 1536 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 15 16 32 1216 1536 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 15 16 32 1216 1536 16 64 2 297105609428491265975789813760 316912650057057350374175801344 4864 6144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode578 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 4864 6144 :=
  inwardBox_splitP inwardNode579 inwardNode582

theorem inwardNode584 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 6144 7424 := by
  have h : (inwardTerminalNumer 13 15 32 1536 1856 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 13 15 32 1536 1856 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 13 15 32 1536 1856 16 128 2 257491528171359097179017838592 297105609428491265975789813760 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode585 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 6144 7424 := by
  have h : (inwardTerminalNumer 15 16 32 1536 1856 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 15 16 32 1536 1856 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 15 16 32 1536 1856 16 32 2 297105609428491265975789813760 316912650057057350374175801344 6144 7424
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode583 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 6144 7424 :=
  inwardBox_splitP inwardNode584 inwardNode585

theorem inwardNode577 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 4864 7424 :=
  inwardBox_splitT inwardNode578 inwardNode583

theorem inwardNode569 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 4864 7424 :=
  inwardBox_splitP inwardNode570 inwardNode577

theorem inwardNode553 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 3200 7424 :=
  inwardBox_splitT inwardNode554 inwardNode569

theorem inwardNode535 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 3200 7424 :=
  inwardBox_splitP inwardNode536 inwardNode553

theorem inwardNode479 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 3200 7424 :=
  inwardBox_splitP inwardNode480 inwardNode535

theorem inwardNode463 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 3200 7424 :=
  inwardBox_splitP inwardNode464 inwardNode479

theorem inwardNode461 : InwardBoxCertified 8 316912650057057350374175801344 3200 7424 :=
  inwardBox_splitP inwardNode462 inwardNode463

theorem inwardNode587 : InwardBoxCertified 8 23611832414348226068480 7424 18432 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 1856 4608 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 1856 4608 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 1856 4608 16 16 2 8 23611832414348226068480 7424 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode592 : InwardBoxCertified 23611832414348226068480 21760664753063325144711168 7424 11776 := by
  have h : (inwardTerminalNumer 10 9216 268435456 1856 2944 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 10 9216 268435456 1856 2944 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 10 9216 268435456 1856 2944 16 32 2 23611832414348226068480 21760664753063325144711168 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode593 : InwardBoxCertified 21760664753063325144711168 232113757366008801543585792 7424 11776 := by
  have h : (inwardTerminalNumer 9 96 262144 1856 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 9 96 262144 1856 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 9 96 262144 1856 2944 16 64 2 21760664753063325144711168 232113757366008801543585792 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode591 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 7424 11776 :=
  inwardBox_splitP inwardNode592 inwardNode593

theorem inwardNode595 : InwardBoxCertified 23611832414348226068480 21760664753063325144711168 11776 18432 := by
  have h : (inwardTerminalNumer 10 9216 268435456 2944 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 10 9216 268435456 2944 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 10 9216 268435456 2944 4608 16 64 2 23611832414348226068480 21760664753063325144711168 11776 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode596 : InwardBoxCertified 21760664753063325144711168 232113757366008801543585792 11776 18432 := by
  have h : (inwardTerminalNumer 9 96 262144 2944 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 9 96 262144 2944 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 9 96 262144 2944 4608 16 128 2 21760664753063325144711168 232113757366008801543585792 11776 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode594 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 11776 18432 :=
  inwardBox_splitP inwardNode595 inwardNode596

theorem inwardNode590 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 7424 18432 :=
  inwardBox_splitT inwardNode591 inwardNode594

theorem inwardNode601 : InwardBoxCertified 232113757366008801543585792 541598767187353870268366848 7424 11776 := by
  have h : (inwardTerminalNumer 12 28 32768 1856 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 12 28 32768 1856 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 12 28 32768 1856 2944 16 64 2 232113757366008801543585792 541598767187353870268366848 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode602 : InwardBoxCertified 541598767187353870268366848 1237940039285380274899124224 7424 11776 := by
  have h : (inwardTerminalNumer 14 32 16384 1856 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 14 32 16384 1856 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 14 32 16384 1856 2944 16 64 2 541598767187353870268366848 1237940039285380274899124224 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode600 : InwardBoxCertified 232113757366008801543585792 1237940039285380274899124224 7424 11776 :=
  inwardBox_splitP inwardNode601 inwardNode602

theorem inwardNode603 : InwardBoxCertified 1237940039285380274899124224 2321137573660088015435857920 7424 11776 := by
  have h : (inwardTerminalNumer 8 15 4096 1856 2944 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 8 15 4096 1856 2944 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 8 15 4096 1856 2944 16 128 2 1237940039285380274899124224 2321137573660088015435857920 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode599 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 7424 11776 :=
  inwardBox_splitP inwardNode600 inwardNode603

theorem inwardNode606 : InwardBoxCertified 232113757366008801543585792 541598767187353870268366848 11776 18432 := by
  have h : (inwardTerminalNumer 12 28 32768 2944 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 12 28 32768 2944 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 12 28 32768 2944 4608 16 64 2 232113757366008801543585792 541598767187353870268366848 11776 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode607 : InwardBoxCertified 541598767187353870268366848 1237940039285380274899124224 11776 18432 := by
  have h : (inwardTerminalNumer 14 32 16384 2944 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 14 32 16384 2944 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 14 32 16384 2944 4608 16 128 2 541598767187353870268366848 1237940039285380274899124224 11776 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode605 : InwardBoxCertified 232113757366008801543585792 1237940039285380274899124224 11776 18432 :=
  inwardBox_splitP inwardNode606 inwardNode607

theorem inwardNode608 : InwardBoxCertified 1237940039285380274899124224 2321137573660088015435857920 11776 18432 := by
  have h : (inwardTerminalNumer 8 15 4096 2944 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch18 (inwardTerminalNumer 8 15 4096 2944 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch18_ok h
  exact @inwardBox_leaf 8 15 4096 2944 4608 16 128 2 1237940039285380274899124224 2321137573660088015435857920 11776 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode604 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 11776 18432 :=
  inwardBox_splitP inwardNode605 inwardNode608

theorem inwardNode598 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 7424 18432 :=
  inwardBox_splitT inwardNode599 inwardNode604

theorem inwardNode611 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 7424 9216 := by
  have h : (inwardTerminalNumer 15 32 4096 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 15 32 4096 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 15 32 4096 1856 2304 16 64 2 2321137573660088015435857920 4951760157141521099596496896 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode612 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 9216 11776 := by
  have h : (inwardTerminalNumer 15 32 4096 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 15 32 4096 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 15 32 4096 2304 2944 16 64 2 2321137573660088015435857920 4951760157141521099596496896 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode610 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 7424 11776 :=
  inwardBox_splitT inwardNode611 inwardNode612

theorem inwardNode614 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 11776 14336 := by
  have h : (inwardTerminalNumer 15 32 4096 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 15 32 4096 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 15 32 4096 2944 3584 16 64 2 2321137573660088015435857920 4951760157141521099596496896 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode615 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 14336 18432 := by
  have h : (inwardTerminalNumer 15 32 4096 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 15 32 4096 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 15 32 4096 3584 4608 16 128 2 2321137573660088015435857920 4951760157141521099596496896 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode613 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 11776 18432 :=
  inwardBox_splitT inwardNode614 inwardNode615

theorem inwardNode609 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 7424 18432 :=
  inwardBox_splitT inwardNode610 inwardNode613

theorem inwardNode597 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 7424 18432 :=
  inwardBox_splitP inwardNode598 inwardNode609

theorem inwardNode589 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 7424 18432 :=
  inwardBox_splitP inwardNode590 inwardNode597

theorem inwardNode621 : InwardBoxCertified 4951760157141521099596496896 7427640235712281649394745344 7424 11776 := by
  have h : (inwardTerminalNumer 8 12 1024 1856 2944 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 8 12 1024 1856 2944 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 8 12 1024 1856 2944 16 128 2 4951760157141521099596496896 7427640235712281649394745344 7424 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode623 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 7424 9216 := by
  have h : (inwardTerminalNumer 12 18 1024 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 12 18 1024 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 12 18 1024 1856 2304 16 64 2 7427640235712281649394745344 11141460353568422474092118016 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode624 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 9216 11776 := by
  have h : (inwardTerminalNumer 12 18 1024 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 12 18 1024 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 12 18 1024 2304 2944 16 64 2 7427640235712281649394745344 11141460353568422474092118016 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode622 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 7424 11776 :=
  inwardBox_splitT inwardNode623 inwardNode624

theorem inwardNode620 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 7424 11776 :=
  inwardBox_splitP inwardNode621 inwardNode622

theorem inwardNode627 : InwardBoxCertified 4951760157141521099596496896 7427640235712281649394745344 11776 14336 := by
  have h : (inwardTerminalNumer 8 12 1024 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 8 12 1024 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 8 12 1024 2944 3584 16 64 2 4951760157141521099596496896 7427640235712281649394745344 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode628 : InwardBoxCertified 4951760157141521099596496896 7427640235712281649394745344 14336 18432 := by
  have h : (inwardTerminalNumer 8 12 1024 3584 4608 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 8 12 1024 3584 4608 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 8 12 1024 3584 4608 16 64 2 4951760157141521099596496896 7427640235712281649394745344 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode626 : InwardBoxCertified 4951760157141521099596496896 7427640235712281649394745344 11776 18432 :=
  inwardBox_splitT inwardNode627 inwardNode628

theorem inwardNode630 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 11776 14336 := by
  have h : (inwardTerminalNumer 12 18 1024 2944 3584 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 12 18 1024 2944 3584 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 12 18 1024 2944 3584 16 64 2 7427640235712281649394745344 11141460353568422474092118016 11776 14336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode631 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 14336 18432 := by
  have h : (inwardTerminalNumer 12 18 1024 3584 4608 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 12 18 1024 3584 4608 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 12 18 1024 3584 4608 16 128 2 7427640235712281649394745344 11141460353568422474092118016 14336 18432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode629 : InwardBoxCertified 7427640235712281649394745344 11141460353568422474092118016 11776 18432 :=
  inwardBox_splitT inwardNode630 inwardNode631

theorem inwardNode625 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 11776 18432 :=
  inwardBox_splitP inwardNode626 inwardNode629

theorem inwardNode619 : InwardBoxCertified 4951760157141521099596496896 11141460353568422474092118016 7424 18432 :=
  inwardBox_splitT inwardNode620 inwardNode625

theorem inwardNode635 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 7424 9216 := by
  have h : (inwardTerminalNumer 9 13 512 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 9 13 512 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 9 13 512 1856 2304 16 64 2 11141460353568422474092118016 16093220510709943573688614912 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode636 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 9216 11776 := by
  have h : (inwardTerminalNumer 9 13 512 2304 2944 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 9 13 512 2304 2944 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 9 13 512 2304 2944 16 64 2 11141460353568422474092118016 16093220510709943573688614912 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode634 : InwardBoxCertified 11141460353568422474092118016 16093220510709943573688614912 7424 11776 :=
  inwardBox_splitT inwardNode635 inwardNode636

theorem inwardNode638 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 7424 9216 := by
  have h : (inwardTerminalNumer 13 20 512 1856 2304 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 13 20 512 1856 2304 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 13 20 512 1856 2304 16 64 2 16093220510709943573688614912 24758800785707605497982484480 7424 9216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode639 : InwardBoxCertified 16093220510709943573688614912 24758800785707605497982484480 9216 11776 := by
  have h : (inwardTerminalNumer 13 20 512 2304 2944 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch19 (inwardTerminalNumer 13 20 512 2304 2944 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch19_ok h
  exact @inwardBox_leaf 13 20 512 2304 2944 16 128 2 16093220510709943573688614912 24758800785707605497982484480 9216 11776
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
