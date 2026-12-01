import SharpKLInwardTree3

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode277 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 480 640 :=
  inwardBox_splitP inwardNode278 inwardNode283

theorem inwardNode292 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 640 736 := by
  have h : (inwardTerminalNumer 10 13 32 160 184 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 13 32 160 184 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 13 32 160 184 16 128 8 198070406285660843983859875840 257491528171359097179017838592 640 736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode293 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 736 832 := by
  have h : (inwardTerminalNumer 10 13 32 184 208 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 13 32 184 208 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 13 32 184 208 16 64 4 198070406285660843983859875840 257491528171359097179017838592 736 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode291 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 640 832 :=
  inwardBox_splitT inwardNode292 inwardNode293

theorem inwardNode296 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 640 736 := by
  have h : (inwardTerminalNumer 13 15 32 160 184 16 512 64 8, inwardTerminalDen 64) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 13 15 32 160 184 16 512 64 8) (inwardTerminalDen 64) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 13 15 32 160 184 16 64 8 257491528171359097179017838592 297105609428491265975789813760 640 736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode297 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 640 736 := by
  have h : (inwardTerminalNumer 15 16 32 160 184 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 15 16 32 160 184 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 15 16 32 160 184 16 32 8 297105609428491265975789813760 316912650057057350374175801344 640 736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode295 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 640 736 :=
  inwardBox_splitP inwardNode296 inwardNode297

theorem inwardNode299 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 736 832 := by
  have h : (inwardTerminalNumer 13 15 32 184 208 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 13 15 32 184 208 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 13 15 32 184 208 16 32 8 257491528171359097179017838592 297105609428491265975789813760 736 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode300 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 736 832 := by
  have h : (inwardTerminalNumer 15 16 32 184 208 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 15 16 32 184 208 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 15 16 32 184 208 16 32 8 297105609428491265975789813760 316912650057057350374175801344 736 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode298 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 736 832 :=
  inwardBox_splitP inwardNode299 inwardNode300

theorem inwardNode294 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 640 832 :=
  inwardBox_splitT inwardNode295 inwardNode298

theorem inwardNode290 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 640 832 :=
  inwardBox_splitP inwardNode291 inwardNode294

theorem inwardNode276 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 480 832 :=
  inwardBox_splitT inwardNode277 inwardNode290

theorem inwardNode268 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 480 832 :=
  inwardBox_splitP inwardNode269 inwardNode276

theorem inwardNode250 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 480 832 :=
  inwardBox_splitP inwardNode251 inwardNode268

theorem inwardNode246 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 480 832 :=
  inwardBox_splitP inwardNode247 inwardNode250

theorem inwardNode244 : InwardBoxCertified 8 316912650057057350374175801344 480 832 :=
  inwardBox_splitP inwardNode245 inwardNode246

theorem inwardNode176 : InwardBoxCertified 8 316912650057057350374175801344 304 832 :=
  inwardBox_splitT inwardNode177 inwardNode244

theorem inwardNode2 : InwardBoxCertified 8 316912650057057350374175801344 16 832 :=
  inwardBox_splitT inwardNode3 inwardNode176

theorem inwardNode303 : InwardBoxCertified 8 23611832414348226068480 832 1600 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 208 400 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 208 400 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 208 400 16 8 2 8 23611832414348226068480 832 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode306 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 832 1600 := by
  have h : (inwardTerminalNumer 10 98304 268435456 208 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 98304 268435456 208 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 98304 268435456 208 400 16 32 2 23611832414348226068480 232113757366008801543585792 832 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode308 : InwardBoxCertified 232113757366008801543585792 2321137573660088015435857920 832 1600 := by
  have h : (inwardTerminalNumer 12 120 32768 208 400 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 12 120 32768 208 400 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 12 120 32768 208 400 16 64 2 232113757366008801543585792 2321137573660088015435857920 832 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode309 : InwardBoxCertified 2321137573660088015435857920 4951760157141521099596496896 832 1600 := by
  have h : (inwardTerminalNumer 15 32 4096 208 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 15 32 4096 208 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 15 32 4096 208 400 16 32 2 2321137573660088015435857920 4951760157141521099596496896 832 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode307 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 832 1600 :=
  inwardBox_splitP inwardNode308 inwardNode309

theorem inwardNode305 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 832 1600 :=
  inwardBox_splitP inwardNode306 inwardNode307

theorem inwardNode315 : InwardBoxCertified 4951760157141521099596496896 12379400392853802748991242240 832 1088 := by
  have h : (inwardTerminalNumer 8 20 1024 208 272 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 8 20 1024 208 272 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 8 20 1024 208 272 16 16 2 4951760157141521099596496896 12379400392853802748991242240 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode316 : InwardBoxCertified 4951760157141521099596496896 12379400392853802748991242240 1088 1600 := by
  have h : (inwardTerminalNumer 8 20 1024 272 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 8 20 1024 272 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 8 20 1024 272 400 16 32 2 4951760157141521099596496896 12379400392853802748991242240 1088 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode314 : InwardBoxCertified 4951760157141521099596496896 12379400392853802748991242240 832 1600 :=
  inwardBox_splitT inwardNode315 inwardNode316

theorem inwardNode318 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 832 1088 := by
  have h : (inwardTerminalNumer 10 24 512 208 272 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 24 512 208 272 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 24 512 208 272 16 32 2 12379400392853802748991242240 29710560942849126597578981376 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode320 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 1088 1344 := by
  have h : (inwardTerminalNumer 10 24 512 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 24 512 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 24 512 272 336 16 32 2 12379400392853802748991242240 29710560942849126597578981376 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode321 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 1344 1600 := by
  have h : (inwardTerminalNumer 10 24 512 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 10 24 512 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 10 24 512 336 400 16 32 2 12379400392853802748991242240 29710560942849126597578981376 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode319 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 1088 1600 :=
  inwardBox_splitT inwardNode320 inwardNode321

theorem inwardNode317 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 832 1600 :=
  inwardBox_splitT inwardNode318 inwardNode319

theorem inwardNode313 : InwardBoxCertified 4951760157141521099596496896 29710560942849126597578981376 832 1600 :=
  inwardBox_splitP inwardNode314 inwardNode317

theorem inwardNode323 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 832 1088 := by
  have h : (inwardTerminalNumer 12 22 256 208 272 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch9 (inwardTerminalNumer 12 22 256 208 272 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch9_ok h
  exact @inwardBox_leaf 12 22 256 208 272 16 32 2 29710560942849126597578981376 54469361728556732095561465856 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode325 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 1088 1344 := by
  have h : (inwardTerminalNumer 12 22 256 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 22 256 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 22 256 272 336 16 32 2 29710560942849126597578981376 54469361728556732095561465856 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode326 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 1344 1600 := by
  have h : (inwardTerminalNumer 12 22 256 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 22 256 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 22 256 336 400 16 32 2 29710560942849126597578981376 54469361728556732095561465856 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode324 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 1088 1600 :=
  inwardBox_splitT inwardNode325 inwardNode326

theorem inwardNode322 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 832 1600 :=
  inwardBox_splitT inwardNode323 inwardNode324

theorem inwardNode312 : InwardBoxCertified 4951760157141521099596496896 54469361728556732095561465856 832 1600 :=
  inwardBox_splitP inwardNode313 inwardNode322

theorem inwardNode329 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 832 1088 := by
  have h : (inwardTerminalNumer 11 18 128 208 272 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 11 18 128 208 272 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 11 18 128 208 272 16 64 2 54469361728556732095561465856 89131682828547379792736944128 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode330 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 832 1088 := by
  have h : (inwardTerminalNumer 9 12 64 208 272 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 9 12 64 208 272 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 9 12 64 208 272 16 32 2 89131682828547379792736944128 118842243771396506390315925504 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode328 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 832 1088 :=
  inwardBox_splitP inwardNode329 inwardNode330

theorem inwardNode333 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 1088 1344 := by
  have h : (inwardTerminalNumer 11 18 128 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 11 18 128 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 11 18 128 272 336 16 32 2 54469361728556732095561465856 89131682828547379792736944128 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode334 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 1344 1600 := by
  have h : (inwardTerminalNumer 11 18 128 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 11 18 128 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 11 18 128 336 400 16 32 2 54469361728556732095561465856 89131682828547379792736944128 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode332 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 1088 1600 :=
  inwardBox_splitT inwardNode333 inwardNode334

theorem inwardNode336 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 1088 1344 := by
  have h : (inwardTerminalNumer 9 12 64 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 9 12 64 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 9 12 64 272 336 16 32 2 89131682828547379792736944128 118842243771396506390315925504 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode337 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 1344 1600 := by
  have h : (inwardTerminalNumer 9 12 64 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 9 12 64 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 9 12 64 336 400 16 32 2 89131682828547379792736944128 118842243771396506390315925504 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode335 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 1088 1600 :=
  inwardBox_splitT inwardNode336 inwardNode337

theorem inwardNode331 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 1088 1600 :=
  inwardBox_splitP inwardNode332 inwardNode335

theorem inwardNode327 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 832 1600 :=
  inwardBox_splitT inwardNode328 inwardNode331

theorem inwardNode311 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 832 1600 :=
  inwardBox_splitP inwardNode312 inwardNode327

theorem inwardNode341 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 832 1088 := by
  have h : (inwardTerminalNumer 12 16 64 208 272 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 16 64 208 272 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 16 64 208 272 16 64 2 118842243771396506390315925504 158456325028528675187087900672 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode342 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 832 1088 := by
  have h : (inwardTerminalNumer 8 10 32 208 272 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 8 10 32 208 272 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 8 10 32 208 272 16 64 4 158456325028528675187087900672 198070406285660843983859875840 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode340 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 832 1088 :=
  inwardBox_splitP inwardNode341 inwardNode342

theorem inwardNode345 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1088 1344 := by
  have h : (inwardTerminalNumer 12 16 64 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 16 64 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 16 64 272 336 16 32 2 118842243771396506390315925504 158456325028528675187087900672 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode346 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1344 1600 := by
  have h : (inwardTerminalNumer 12 16 64 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 16 64 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 16 64 336 400 16 32 2 118842243771396506390315925504 158456325028528675187087900672 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode344 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 1088 1600 :=
  inwardBox_splitT inwardNode345 inwardNode346

theorem inwardNode348 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1088 1344 := by
  have h : (inwardTerminalNumer 8 10 32 272 336 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 8 10 32 272 336 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 8 10 32 272 336 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1088 1344
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode349 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1344 1600 := by
  have h : (inwardTerminalNumer 8 10 32 336 400 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 8 10 32 336 400 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 8 10 32 336 400 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1344 1600
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode347 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1088 1600 :=
  inwardBox_splitT inwardNode348 inwardNode349

theorem inwardNode343 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 1088 1600 :=
  inwardBox_splitP inwardNode344 inwardNode347

theorem inwardNode339 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 832 1600 :=
  inwardBox_splitT inwardNode340 inwardNode343

theorem inwardNode353 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 832 1088 := by
  have h : (inwardTerminalNumer 10 12 32 208 272 16 512 128 4, inwardTerminalDen 128) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 10 12 32 208 272 16 512 128 4) (inwardTerminalDen 128) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 10 12 32 208 272 16 128 4 198070406285660843983859875840 237684487542793012780631851008 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode354 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 832 1088 := by
  have h : (inwardTerminalNumer 12 13 32 208 272 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch10 (inwardTerminalNumer 12 13 32 208 272 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch10_ok h
  exact @inwardBox_leaf 12 13 32 208 272 16 32 4 237684487542793012780631851008 257491528171359097179017838592 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode352 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 832 1088 :=
  inwardBox_splitP inwardNode353 inwardNode354

theorem inwardNode357 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 832 928 := by
  have h : (inwardTerminalNumer 13 15 32 208 232 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 13 15 32 208 232 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 13 15 32 208 232 16 32 8 257491528171359097179017838592 297105609428491265975789813760 832 928
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode358 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 928 1088 := by
  have h : (inwardTerminalNumer 13 15 32 232 272 16 512 64 8, inwardTerminalDen 64) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 13 15 32 232 272 16 512 64 8) (inwardTerminalDen 64) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 13 15 32 232 272 16 64 8 257491528171359097179017838592 297105609428491265975789813760 928 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode356 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 832 1088 :=
  inwardBox_splitT inwardNode357 inwardNode358

theorem inwardNode359 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 832 1088 := by
  have h : (inwardTerminalNumer 15 16 32 208 272 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch11 (inwardTerminalNumer 15 16 32 208 272 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch11_ok h
  exact @inwardBox_leaf 15 16 32 208 272 16 128 8 297105609428491265975789813760 316912650057057350374175801344 832 1088
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
