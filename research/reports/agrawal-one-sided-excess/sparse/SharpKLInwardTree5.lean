import SharpKLInwardTree4

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode355 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 832 1088 :=
  inwardBox_splitP inwardNode356 inwardNode359

theorem inwardNode351 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 832 1088 :=
  inwardBox_splitP inwardNode352 inwardNode355

theorem inwardNode363 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1088 1344 := by
  have h : (inwardTerminalNumer 10 12 32 272 336 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 10 12 32 272 336 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 10 12 32 272 336 16 64 4 198070406285660843983859875840 237684487542793012780631851008 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode364 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 1088 1344 := by
  have h : (inwardTerminalNumer 12 13 32 272 336 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 12 13 32 272 336 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 12 13 32 272 336 16 32 4 237684487542793012780631851008 257491528171359097179017838592 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode362 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1088 1344 :=
  inwardBox_splitP inwardNode363 inwardNode364

theorem inwardNode365 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1344 1600 := by
  have h : (inwardTerminalNumer 10 13 32 336 400 16 512 128 4, inwardTerminalDen 128) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 10 13 32 336 400 16 512 128 4) (inwardTerminalDen 128) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 10 13 32 336 400 16 128 4 198070406285660843983859875840 257491528171359097179017838592 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode361 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 1088 1600 :=
  inwardBox_splitT inwardNode362 inwardNode365

theorem inwardNode368 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 1088 1344 := by
  have h : (inwardTerminalNumer 13 15 32 272 336 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 13 15 32 272 336 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 13 15 32 272 336 16 64 4 257491528171359097179017838592 297105609428491265975789813760 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode369 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 1088 1344 := by
  have h : (inwardTerminalNumer 15 16 32 272 336 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 15 16 32 272 336 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 15 16 32 272 336 16 32 8 297105609428491265975789813760 316912650057057350374175801344 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode367 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1088 1344 :=
  inwardBox_splitP inwardNode368 inwardNode369

theorem inwardNode371 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 1344 1600 := by
  have h : (inwardTerminalNumer 13 15 32 336 400 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 13 15 32 336 400 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 13 15 32 336 400 16 64 4 257491528171359097179017838592 297105609428491265975789813760 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode372 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 1344 1600 := by
  have h : (inwardTerminalNumer 15 16 32 336 400 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 15 16 32 336 400 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 15 16 32 336 400 16 32 4 297105609428491265975789813760 316912650057057350374175801344 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode370 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1344 1600 :=
  inwardBox_splitP inwardNode371 inwardNode372

theorem inwardNode366 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 1088 1600 :=
  inwardBox_splitT inwardNode367 inwardNode370

theorem inwardNode360 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 1088 1600 :=
  inwardBox_splitP inwardNode361 inwardNode366

theorem inwardNode350 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 832 1600 :=
  inwardBox_splitT inwardNode351 inwardNode360

theorem inwardNode338 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 832 1600 :=
  inwardBox_splitP inwardNode339 inwardNode350

theorem inwardNode310 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 832 1600 :=
  inwardBox_splitP inwardNode311 inwardNode338

theorem inwardNode304 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 832 1600 :=
  inwardBox_splitP inwardNode305 inwardNode310

theorem inwardNode302 : InwardBoxCertified 8 316912650057057350374175801344 832 1600 :=
  inwardBox_splitP inwardNode303 inwardNode304

theorem inwardNode374 : InwardBoxCertified 8 23611832414348226068480 1600 3200 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 400 800 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 400 800 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 400 800 16 8 2 8 23611832414348226068480 1600 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode377 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 1600 3200 := by
  have h : (inwardTerminalNumer 10 98304 268435456 400 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 10 98304 268435456 400 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 10 98304 268435456 400 800 16 64 2 23611832414348226068480 232113757366008801543585792 1600 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode380 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 1600 2176 := by
  have h : (inwardTerminalNumer 12 120 32768 400 544 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 12 120 32768 400 544 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 12 120 32768 400 544 16 32 2 232113757366008801543585792 2321137573660088015435857920 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode381 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 2176 3200 := by
  have h : (inwardTerminalNumer 12 120 32768 544 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 12 120 32768 544 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 12 120 32768 544 800 16 64 2 232113757366008801543585792 2321137573660088015435857920 2176 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode379 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 1600 3200 :=
  inwardBox_splitT inwardNode380 inwardNode381

theorem inwardNode383 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 1600 2176 := by
  have h : (inwardTerminalNumer 15 32 4096 400 544 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 15 32 4096 400 544 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 15 32 4096 400 544 16 16 2 2321137573660088015435857920 4951760157141521099596496896 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode384 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 2176 3200 := by
  have h : (inwardTerminalNumer 15 32 4096 544 800 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 15 32 4096 544 800 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 15 32 4096 544 800 16 32 2 2321137573660088015435857920 4951760157141521099596496896 2176 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode382 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 1600 3200 :=
  inwardBox_splitT inwardNode383 inwardNode384

theorem inwardNode378 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 1600 3200 :=
  inwardBox_splitP inwardNode379 inwardNode382

theorem inwardNode376 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 1600 3200 :=
  inwardBox_splitP inwardNode377 inwardNode378

theorem inwardNode389 : InwardBoxCertified 4951760157141521099596496896 16093220510709943573688614912 1600 2176 := by
  have h : (inwardTerminalNumer 8 26 1024 400 544 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 8 26 1024 400 544 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 8 26 1024 400 544 16 128 2 4951760157141521099596496896 16093220510709943573688614912 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode391 : InwardBoxCertified 4951760157141521099596496896 8665580274997661924293869568 2176 3200 := by
  have h : (inwardTerminalNumer 8 14 1024 544 800 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 8 14 1024 544 800 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 8 14 1024 544 800 16 32 2 4951760157141521099596496896 8665580274997661924293869568 2176 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode392 : InwardBoxCertified 8665580274997661924293869568 16093220510709943573688614912 2176 3200 := by
  have h : (inwardTerminalNumer 14 26 1024 544 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 14 26 1024 544 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 14 26 1024 544 800 16 64 2 8665580274997661924293869568 16093220510709943573688614912 2176 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode390 : InwardBoxCertified 4951760157141521099596496896 16093220510709943573688614912 2176 3200 :=
  inwardBox_splitP inwardNode391 inwardNode392

theorem inwardNode388 : InwardBoxCertified 4951760157141521099596496896 16093220510709943573688614912 1600 3200 :=
  inwardBox_splitT inwardNode389 inwardNode390

theorem inwardNode395 : InwardBoxCertified 16093220510709943573688614912 29710560942849126597578981376 1600 2176 := by
  have h : (inwardTerminalNumer 13 24 512 400 544 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 13 24 512 400 544 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 13 24 512 400 544 16 64 2 16093220510709943573688614912 29710560942849126597578981376 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode397 : InwardBoxCertified 16093220510709943573688614912 29710560942849126597578981376 2176 2688 := by
  have h : (inwardTerminalNumer 13 24 512 544 672 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 13 24 512 544 672 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 13 24 512 544 672 16 32 2 16093220510709943573688614912 29710560942849126597578981376 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode398 : InwardBoxCertified 16093220510709943573688614912 29710560942849126597578981376 2688 3200 := by
  have h : (inwardTerminalNumer 13 24 512 672 800 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 13 24 512 672 800 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 13 24 512 672 800 16 32 2 16093220510709943573688614912 29710560942849126597578981376 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode396 : InwardBoxCertified 16093220510709943573688614912 29710560942849126597578981376 2176 3200 :=
  inwardBox_splitT inwardNode397 inwardNode398

theorem inwardNode394 : InwardBoxCertified 16093220510709943573688614912 29710560942849126597578981376 1600 3200 :=
  inwardBox_splitT inwardNode395 inwardNode396

theorem inwardNode400 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 1600 2176 := by
  have h : (inwardTerminalNumer 12 22 256 400 544 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 12 22 256 400 544 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 12 22 256 400 544 16 128 2 29710560942849126597578981376 54469361728556732095561465856 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode402 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 2176 2688 := by
  have h : (inwardTerminalNumer 12 22 256 544 672 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 12 22 256 544 672 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 12 22 256 544 672 16 64 2 29710560942849126597578981376 54469361728556732095561465856 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode403 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 2688 3200 := by
  have h : (inwardTerminalNumer 12 22 256 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 12 22 256 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 12 22 256 672 800 16 64 2 29710560942849126597578981376 54469361728556732095561465856 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode401 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 2176 3200 :=
  inwardBox_splitT inwardNode402 inwardNode403

theorem inwardNode399 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 1600 3200 :=
  inwardBox_splitT inwardNode400 inwardNode401

theorem inwardNode393 : InwardBoxCertified 16093220510709943573688614912 54469361728556732095561465856 1600 3200 :=
  inwardBox_splitP inwardNode394 inwardNode399

theorem inwardNode387 : InwardBoxCertified 4951760157141521099596496896 54469361728556732095561465856 1600 3200 :=
  inwardBox_splitP inwardNode388 inwardNode393

theorem inwardNode407 : InwardBoxCertified 54469361728556732095561465856 69324642199981295394350956544 1600 2176 := by
  have h : (inwardTerminalNumer 11 14 128 400 544 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 11 14 128 400 544 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 11 14 128 400 544 16 32 2 54469361728556732095561465856 69324642199981295394350956544 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode408 : InwardBoxCertified 69324642199981295394350956544 89131682828547379792736944128 1600 2176 := by
  have h : (inwardTerminalNumer 14 18 128 400 544 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 14 18 128 400 544 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 14 18 128 400 544 16 32 2 69324642199981295394350956544 89131682828547379792736944128 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode406 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 1600 2176 :=
  inwardBox_splitP inwardNode407 inwardNode408

theorem inwardNode409 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 1600 2176 := by
  have h : (inwardTerminalNumer 9 12 64 400 544 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 9 12 64 400 544 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 9 12 64 400 544 16 64 2 89131682828547379792736944128 118842243771396506390315925504 1600 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode405 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 1600 2176 :=
  inwardBox_splitP inwardNode406 inwardNode409

theorem inwardNode412 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 2176 2688 := by
  have h : (inwardTerminalNumer 11 18 128 544 672 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 11 18 128 544 672 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 11 18 128 544 672 16 128 2 54469361728556732095561465856 89131682828547379792736944128 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode413 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 2688 3200 := by
  have h : (inwardTerminalNumer 11 18 128 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 11 18 128 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 11 18 128 672 800 16 64 2 54469361728556732095561465856 89131682828547379792736944128 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode411 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 2176 3200 :=
  inwardBox_splitT inwardNode412 inwardNode413

theorem inwardNode415 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 2176 2688 := by
  have h : (inwardTerminalNumer 9 12 64 544 672 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 9 12 64 544 672 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 9 12 64 544 672 16 32 2 89131682828547379792736944128 118842243771396506390315925504 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode416 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 2688 3200 := by
  have h : (inwardTerminalNumer 9 12 64 672 800 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch12 (inwardTerminalNumer 9 12 64 672 800 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch12_ok h
  exact @inwardBox_leaf 9 12 64 672 800 16 32 2 89131682828547379792736944128 118842243771396506390315925504 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode414 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 2176 3200 :=
  inwardBox_splitT inwardNode415 inwardNode416

theorem inwardNode410 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 2176 3200 :=
  inwardBox_splitP inwardNode411 inwardNode414

theorem inwardNode404 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 1600 3200 :=
  inwardBox_splitT inwardNode405 inwardNode410

theorem inwardNode386 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 1600 3200 :=
  inwardBox_splitP inwardNode387 inwardNode404

theorem inwardNode421 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1600 1856 := by
  have h : (inwardTerminalNumer 12 16 64 400 464 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 12 16 64 400 464 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 12 16 64 400 464 16 32 2 118842243771396506390315925504 158456325028528675187087900672 1600 1856
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode422 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1856 2176 := by
  have h : (inwardTerminalNumer 12 16 64 464 544 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 12 16 64 464 544 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 12 16 64 464 544 16 32 2 118842243771396506390315925504 158456325028528675187087900672 1856 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode420 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1600 2176 :=
  inwardBox_splitT inwardNode421 inwardNode422

theorem inwardNode424 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1600 1856 := by
  have h : (inwardTerminalNumer 8 10 32 400 464 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 8 10 32 400 464 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 8 10 32 400 464 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1600 1856
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode425 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1856 2176 := by
  have h : (inwardTerminalNumer 8 10 32 464 544 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 8 10 32 464 544 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 8 10 32 464 544 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1856 2176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode423 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1600 2176 :=
  inwardBox_splitT inwardNode424 inwardNode425

theorem inwardNode419 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 1600 2176 :=
  inwardBox_splitP inwardNode420 inwardNode423

theorem inwardNode428 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 2176 2688 := by
  have h : (inwardTerminalNumer 12 16 64 544 672 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 12 16 64 544 672 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 12 16 64 544 672 16 64 2 118842243771396506390315925504 158456325028528675187087900672 2176 2688
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode429 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 2688 3200 := by
  have h : (inwardTerminalNumer 12 16 64 672 800 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch13 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch13 (inwardTerminalNumer 12 16 64 672 800 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch13_ok h
  exact @inwardBox_leaf 12 16 64 672 800 16 64 2 118842243771396506390315925504 158456325028528675187087900672 2688 3200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
