import SharpKLInwardTree2

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode216 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 384 480 :=
  inwardBox_splitP inwardNode217 inwardNode220

theorem inwardNode208 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 304 480 :=
  inwardBox_splitT inwardNode209 inwardNode216

theorem inwardNode225 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 304 336 := by
  have h : (inwardTerminalNumer 13 14 32 76 84 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 13 14 32 76 84 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 13 14 32 76 84 16 32 16 257491528171359097179017838592 277298568799925181577403826176 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode226 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 304 336 := by
  have h : (inwardTerminalNumer 14 15 32 76 84 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 14 15 32 76 84 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 14 15 32 76 84 16 64 16 277298568799925181577403826176 297105609428491265975789813760 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode224 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 304 336 :=
  inwardBox_splitP inwardNode225 inwardNode226

theorem inwardNode228 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 336 384 := by
  have h : (inwardTerminalNumer 13 14 32 84 96 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 13 14 32 84 96 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 13 14 32 84 96 16 32 16 257491528171359097179017838592 277298568799925181577403826176 336 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode229 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 336 384 := by
  have h : (inwardTerminalNumer 14 15 32 84 96 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 14 15 32 84 96 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 14 15 32 84 96 16 128 16 277298568799925181577403826176 297105609428491265975789813760 336 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode227 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 336 384 :=
  inwardBox_splitP inwardNode228 inwardNode229

theorem inwardNode223 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 304 384 :=
  inwardBox_splitT inwardNode224 inwardNode227

theorem inwardNode231 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 304 336 := by
  have h : (inwardTerminalNumer 15 16 32 76 84 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 15 16 32 76 84 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 15 16 32 76 84 16 128 16 297105609428491265975789813760 316912650057057350374175801344 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode233 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 336 352 := by
  have h : (inwardTerminalNumer 15 16 32 84 88 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 15 16 32 84 88 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 15 16 32 84 88 16 32 16 297105609428491265975789813760 316912650057057350374175801344 336 352
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode234 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 352 384 := by
  have h : (inwardTerminalNumer 15 16 32 88 96 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 15 16 32 88 96 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 15 16 32 88 96 16 64 16 297105609428491265975789813760 316912650057057350374175801344 352 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode232 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 336 384 :=
  inwardBox_splitT inwardNode233 inwardNode234

theorem inwardNode230 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 304 384 :=
  inwardBox_splitT inwardNode231 inwardNode232

theorem inwardNode222 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 304 384 :=
  inwardBox_splitP inwardNode223 inwardNode230

theorem inwardNode238 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 384 432 := by
  have h : (inwardTerminalNumer 13 14 32 96 108 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 13 14 32 96 108 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 13 14 32 96 108 16 32 16 257491528171359097179017838592 277298568799925181577403826176 384 432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode239 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 384 432 := by
  have h : (inwardTerminalNumer 14 15 32 96 108 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 14 15 32 96 108 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 14 15 32 96 108 16 32 16 277298568799925181577403826176 297105609428491265975789813760 384 432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode237 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 384 432 :=
  inwardBox_splitP inwardNode238 inwardNode239

theorem inwardNode240 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 432 480 := by
  have h : (inwardTerminalNumer 13 15 32 108 120 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 13 15 32 108 120 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 13 15 32 108 120 16 128 16 257491528171359097179017838592 297105609428491265975789813760 432 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode236 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 384 480 :=
  inwardBox_splitT inwardNode237 inwardNode240

theorem inwardNode242 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 384 432 := by
  have h : (inwardTerminalNumer 15 16 32 96 108 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 15 16 32 96 108 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 15 16 32 96 108 16 64 16 297105609428491265975789813760 316912650057057350374175801344 384 432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode243 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 432 480 := by
  have h : (inwardTerminalNumer 15 16 32 108 120 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 15 16 32 108 120 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 15 16 32 108 120 16 32 16 297105609428491265975789813760 316912650057057350374175801344 432 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode241 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 384 480 :=
  inwardBox_splitT inwardNode242 inwardNode243

theorem inwardNode235 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 384 480 :=
  inwardBox_splitP inwardNode236 inwardNode241

theorem inwardNode221 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 304 480 :=
  inwardBox_splitT inwardNode222 inwardNode235

theorem inwardNode207 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 304 480 :=
  inwardBox_splitP inwardNode208 inwardNode221

theorem inwardNode197 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 304 480 :=
  inwardBox_splitP inwardNode198 inwardNode207

theorem inwardNode183 : InwardBoxCertified 4951760157141521099596496896 316912650057057350374175801344 304 480 :=
  inwardBox_splitP inwardNode184 inwardNode197

theorem inwardNode179 : InwardBoxCertified 23611832414348226068480 316912650057057350374175801344 304 480 :=
  inwardBox_splitP inwardNode180 inwardNode183

theorem inwardNode177 : InwardBoxCertified 8 316912650057057350374175801344 304 480 :=
  inwardBox_splitP inwardNode178 inwardNode179

theorem inwardNode245 : InwardBoxCertified 8 23611832414348226068480 480 832 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 120 208 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 120 208 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 120 208 16 8 2 8 23611832414348226068480 480 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode248 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 480 832 := by
  have h : (inwardTerminalNumer 10 98304 268435456 120 208 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 10 98304 268435456 120 208 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 10 98304 268435456 120 208 16 8 2 23611832414348226068480 232113757366008801543585792 480 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode249 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 480 832 := by
  have h : (inwardTerminalNumer 12 256 32768 120 208 16 512 64 2, inwardTerminalDen 64) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 12 256 32768 120 208 16 512 64 2) (inwardTerminalDen 64) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 12 256 32768 120 208 16 64 2 232113757366008801543585792 4951760157141521099596496896 480 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode247 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 480 832 :=
  inwardBox_splitP inwardNode248 inwardNode249

theorem inwardNode254 : InwardBoxCertified 4951760157141521099596496896 29710560942849126597578981376 480 640 := by
  have h : (inwardTerminalNumer 8 48 1024 120 160 16 512 128 2, inwardTerminalDen 128) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 8 48 1024 120 160 16 512 128 2) (inwardTerminalDen 128) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 8 48 1024 120 160 16 128 2 4951760157141521099596496896 29710560942849126597578981376 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode256 : InwardBoxCertified 4951760157141521099596496896 12379400392853802748991242240 640 832 := by
  have h : (inwardTerminalNumer 8 20 1024 160 208 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 8 20 1024 160 208 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 8 20 1024 160 208 16 16 2 4951760157141521099596496896 12379400392853802748991242240 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode257 : InwardBoxCertified 12379400392853802748991242240 29710560942849126597578981376 640 832 := by
  have h : (inwardTerminalNumer 10 24 512 160 208 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 10 24 512 160 208 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 10 24 512 160 208 16 32 2 12379400392853802748991242240 29710560942849126597578981376 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode255 : InwardBoxCertified 4951760157141521099596496896 29710560942849126597578981376 640 832 :=
  inwardBox_splitP inwardNode256 inwardNode257

theorem inwardNode253 : InwardBoxCertified 4951760157141521099596496896 29710560942849126597578981376 480 832 :=
  inwardBox_splitT inwardNode254 inwardNode255

theorem inwardNode259 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 480 640 := by
  have h : (inwardTerminalNumer 12 22 256 120 160 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch7 (inwardTerminalNumer 12 22 256 120 160 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch7_ok h
  exact @inwardBox_leaf 12 22 256 120 160 16 32 2 29710560942849126597578981376 54469361728556732095561465856 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode260 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 640 832 := by
  have h : (inwardTerminalNumer 12 22 256 160 208 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 12 22 256 160 208 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 12 22 256 160 208 16 32 2 29710560942849126597578981376 54469361728556732095561465856 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode258 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 480 832 :=
  inwardBox_splitT inwardNode259 inwardNode260

theorem inwardNode252 : InwardBoxCertified 4951760157141521099596496896 54469361728556732095561465856 480 832 :=
  inwardBox_splitP inwardNode253 inwardNode258

theorem inwardNode263 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 480 640 := by
  have h : (inwardTerminalNumer 11 18 128 120 160 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 11 18 128 120 160 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 11 18 128 120 160 16 32 2 54469361728556732095561465856 89131682828547379792736944128 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode264 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 480 640 := by
  have h : (inwardTerminalNumer 9 12 64 120 160 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 9 12 64 120 160 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 9 12 64 120 160 16 32 4 89131682828547379792736944128 118842243771396506390315925504 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode262 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 480 640 :=
  inwardBox_splitP inwardNode263 inwardNode264

theorem inwardNode266 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 640 832 := by
  have h : (inwardTerminalNumer 11 18 128 160 208 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 11 18 128 160 208 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 11 18 128 160 208 16 32 2 54469361728556732095561465856 89131682828547379792736944128 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode267 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 640 832 := by
  have h : (inwardTerminalNumer 9 12 64 160 208 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 9 12 64 160 208 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 9 12 64 160 208 16 32 2 89131682828547379792736944128 118842243771396506390315925504 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode265 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 640 832 :=
  inwardBox_splitP inwardNode266 inwardNode267

theorem inwardNode261 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 480 832 :=
  inwardBox_splitT inwardNode262 inwardNode265

theorem inwardNode251 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 480 832 :=
  inwardBox_splitP inwardNode252 inwardNode261

theorem inwardNode271 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 480 640 := by
  have h : (inwardTerminalNumer 12 16 64 120 160 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 12 16 64 120 160 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 12 16 64 120 160 16 64 4 118842243771396506390315925504 158456325028528675187087900672 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode272 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 480 640 := by
  have h : (inwardTerminalNumer 8 10 32 120 160 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 8 10 32 120 160 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 8 10 32 120 160 16 128 8 158456325028528675187087900672 198070406285660843983859875840 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode270 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 480 640 :=
  inwardBox_splitP inwardNode271 inwardNode272

theorem inwardNode274 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 640 832 := by
  have h : (inwardTerminalNumer 12 16 64 160 208 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 12 16 64 160 208 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 12 16 64 160 208 16 64 4 118842243771396506390315925504 158456325028528675187087900672 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode275 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 640 832 := by
  have h : (inwardTerminalNumer 8 10 32 160 208 16 512 64 4, inwardTerminalDen 64) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 8 10 32 160 208 16 512 64 4) (inwardTerminalDen 64) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 8 10 32 160 208 16 64 4 158456325028528675187087900672 198070406285660843983859875840 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode273 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 640 832 :=
  inwardBox_splitP inwardNode274 inwardNode275

theorem inwardNode269 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 480 832 :=
  inwardBox_splitT inwardNode270 inwardNode273

theorem inwardNode279 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 480 544 := by
  have h : (inwardTerminalNumer 10 13 32 120 136 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 10 13 32 120 136 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 10 13 32 120 136 16 128 8 198070406285660843983859875840 257491528171359097179017838592 480 544
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode281 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 544 640 := by
  have h : (inwardTerminalNumer 10 12 32 136 160 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 10 12 32 136 160 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 10 12 32 136 160 16 32 8 198070406285660843983859875840 237684487542793012780631851008 544 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode282 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 544 640 := by
  have h : (inwardTerminalNumer 12 13 32 136 160 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 12 13 32 136 160 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 12 13 32 136 160 16 16 8 237684487542793012780631851008 257491528171359097179017838592 544 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode280 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 544 640 :=
  inwardBox_splitP inwardNode281 inwardNode282

theorem inwardNode278 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 480 640 :=
  inwardBox_splitT inwardNode279 inwardNode280

theorem inwardNode285 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 480 544 := by
  have h : (inwardTerminalNumer 13 15 32 120 136 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 13 15 32 120 136 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 13 15 32 120 136 16 128 16 257491528171359097179017838592 297105609428491265975789813760 480 544
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode286 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 480 544 := by
  have h : (inwardTerminalNumer 15 16 32 120 136 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 15 16 32 120 136 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 15 16 32 120 136 16 32 16 297105609428491265975789813760 316912650057057350374175801344 480 544
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode284 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 480 544 :=
  inwardBox_splitP inwardNode285 inwardNode286

theorem inwardNode288 : InwardBoxCertified 257491528171359097179017838592 297105609428491265975789813760 544 640 := by
  have h : (inwardTerminalNumer 13 15 32 136 160 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 13 15 32 136 160 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 13 15 32 136 160 16 128 8 257491528171359097179017838592 297105609428491265975789813760 544 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode289 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 544 640 := by
  have h : (inwardTerminalNumer 15 16 32 136 160 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch8 (inwardTerminalNumer 15 16 32 136 160 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch8_ok h
  exact @inwardBox_leaf 15 16 32 136 160 16 64 16 297105609428491265975789813760 316912650057057350374175801344 544 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode287 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 544 640 :=
  inwardBox_splitP inwardNode288 inwardNode289

theorem inwardNode283 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 480 640 :=
  inwardBox_splitT inwardNode284 inwardNode287

end SharpKL
