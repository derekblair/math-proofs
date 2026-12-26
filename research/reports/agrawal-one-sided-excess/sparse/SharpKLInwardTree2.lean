import SharpKLInwardTree1

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode155 : InwardBoxCertified 277298568799925181577403826176 316912650057057350374175801344 200 224 :=
  inwardBox_splitP inwardNode156 inwardNode157

theorem inwardNode159 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 224 256 := by
  have h : (inwardTerminalNumer 14 15 32 56 64 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 14 15 32 56 64 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 14 15 32 56 64 16 64 16 277298568799925181577403826176 297105609428491265975789813760 224 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode160 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 224 256 := by
  have h : (inwardTerminalNumer 15 16 32 56 64 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 15 16 32 56 64 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 15 16 32 56 64 16 128 16 297105609428491265975789813760 316912650057057350374175801344 224 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode158 : InwardBoxCertified 277298568799925181577403826176 316912650057057350374175801344 224 256 :=
  inwardBox_splitP inwardNode159 inwardNode160

theorem inwardNode154 : InwardBoxCertified 277298568799925181577403826176 316912650057057350374175801344 200 256 :=
  inwardBox_splitT inwardNode155 inwardNode158

theorem inwardNode146 : InwardBoxCertified 237684487542793012780631851008 316912650057057350374175801344 200 256 :=
  inwardBox_splitP inwardNode147 inwardNode154

theorem inwardNode163 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 256 304 := by
  have h : (inwardTerminalNumer 12 13 32 64 76 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 12 13 32 64 76 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 12 13 32 64 76 16 128 16 237684487542793012780631851008 257491528171359097179017838592 256 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode165 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 256 272 := by
  have h : (inwardTerminalNumer 13 14 32 64 68 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 13 14 32 64 68 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 13 14 32 64 68 16 16 16 257491528171359097179017838592 277298568799925181577403826176 256 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode166 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 272 304 := by
  have h : (inwardTerminalNumer 13 14 32 68 76 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 13 14 32 68 76 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 13 14 32 68 76 16 32 16 257491528171359097179017838592 277298568799925181577403826176 272 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode164 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 256 304 :=
  inwardBox_splitT inwardNode165 inwardNode166

theorem inwardNode162 : InwardBoxCertified 237684487542793012780631851008 277298568799925181577403826176 256 304 :=
  inwardBox_splitP inwardNode163 inwardNode164

theorem inwardNode169 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 256 272 := by
  have h : (inwardTerminalNumer 14 15 32 64 68 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 14 15 32 64 68 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 14 15 32 64 68 16 32 16 277298568799925181577403826176 297105609428491265975789813760 256 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode170 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 272 304 := by
  have h : (inwardTerminalNumer 14 15 32 68 76 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 14 15 32 68 76 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 14 15 32 68 76 16 64 16 277298568799925181577403826176 297105609428491265975789813760 272 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode168 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 256 304 :=
  inwardBox_splitT inwardNode169 inwardNode170

theorem inwardNode172 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 256 272 := by
  have h : (inwardTerminalNumer 15 16 32 64 68 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 15 16 32 64 68 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 15 16 32 64 68 16 32 16 297105609428491265975789813760 316912650057057350374175801344 256 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode174 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 272 288 := by
  have h : (inwardTerminalNumer 15 16 32 68 72 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 15 16 32 68 72 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 15 16 32 68 72 16 32 16 297105609428491265975789813760 316912650057057350374175801344 272 288
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode175 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 288 304 := by
  have h : (inwardTerminalNumer 15 16 32 72 76 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 15 16 32 72 76 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 15 16 32 72 76 16 32 16 297105609428491265975789813760 316912650057057350374175801344 288 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode173 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 272 304 :=
  inwardBox_splitT inwardNode174 inwardNode175

theorem inwardNode171 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 256 304 :=
  inwardBox_splitT inwardNode172 inwardNode173

theorem inwardNode167 : InwardBoxCertified 277298568799925181577403826176 316912650057057350374175801344 256 304 :=
  inwardBox_splitP inwardNode168 inwardNode171

theorem inwardNode161 : InwardBoxCertified 237684487542793012780631851008 316912650057057350374175801344 256 304 :=
  inwardBox_splitP inwardNode162 inwardNode167

theorem inwardNode145 : InwardBoxCertified 237684487542793012780631851008 316912650057057350374175801344 200 304 :=
  inwardBox_splitT inwardNode146 inwardNode161

theorem inwardNode127 : InwardBoxCertified 158456325028528675187087900672 316912650057057350374175801344 200 304 :=
  inwardBox_splitP inwardNode128 inwardNode145

theorem inwardNode111 : InwardBoxCertified 22282920707136844948184236032 316912650057057350374175801344 200 304 :=
  inwardBox_splitP inwardNode112 inwardNode127

theorem inwardNode37 : InwardBoxCertified 22282920707136844948184236032 316912650057057350374175801344 56 304 :=
  inwardBox_splitT inwardNode38 inwardNode111

theorem inwardNode25 : InwardBoxCertified 1702167554017397877986295808 316912650057057350374175801344 56 304 :=
  inwardBox_splitP inwardNode26 inwardNode37

theorem inwardNode21 : InwardBoxCertified 1702167554017397877986295808 316912650057057350374175801344 32 304 :=
  inwardBox_splitT inwardNode22 inwardNode25

theorem inwardNode13 : InwardBoxCertified 276701161105643274240 316912650057057350374175801344 32 304 :=
  inwardBox_splitP inwardNode14 inwardNode21

theorem inwardNode11 : InwardBoxCertified 270215977642229760 316912650057057350374175801344 32 304 :=
  inwardBox_splitP inwardNode12 inwardNode13

theorem inwardNode9 : InwardBoxCertified 26388279066624 316912650057057350374175801344 32 304 :=
  inwardBox_splitP inwardNode10 inwardNode11

theorem inwardNode7 : InwardBoxCertified 117440512 316912650057057350374175801344 32 304 :=
  inwardBox_splitP inwardNode8 inwardNode9

theorem inwardNode5 : InwardBoxCertified 117440512 316912650057057350374175801344 16 304 :=
  inwardBox_splitT inwardNode6 inwardNode7

theorem inwardNode3 : InwardBoxCertified 8 316912650057057350374175801344 16 304 :=
  inwardBox_splitP inwardNode4 inwardNode5

theorem inwardNode178 : InwardBoxCertified 8 23611832414348226068480 304 480 := by
  have h : (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 76 120 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 76 120 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 8 23611832414348226068480 633825300114114700748351602688 76 120 16 8 2 8 23611832414348226068480 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode181 : InwardBoxCertified 23611832414348226068480 232113757366008801543585792 304 480 := by
  have h : (inwardTerminalNumer 10 98304 268435456 76 120 16 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 10 98304 268435456 76 120 16 512 8 2) (inwardTerminalDen 8) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 10 98304 268435456 76 120 16 8 2 23611832414348226068480 232113757366008801543585792 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode182 : InwardBoxCertified 232113757366008801543585792 4951760157141521099596496896 304 480 := by
  have h : (inwardTerminalNumer 12 256 32768 76 120 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 12 256 32768 76 120 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 12 256 32768 76 120 16 16 2 232113757366008801543585792 4951760157141521099596496896 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode180 : InwardBoxCertified 23611832414348226068480 4951760157141521099596496896 304 480 :=
  inwardBox_splitP inwardNode181 inwardNode182

theorem inwardNode187 : InwardBoxCertified 4951760157141521099596496896 18569100589280704123486863360 304 480 := by
  have h : (inwardTerminalNumer 8 30 1024 76 120 16 512 32 2, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 8 30 1024 76 120 16 512 32 2) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 8 30 1024 76 120 16 32 2 4951760157141521099596496896 18569100589280704123486863360 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode188 : InwardBoxCertified 18569100589280704123486863360 29710560942849126597578981376 304 480 := by
  have h : (inwardTerminalNumer 15 24 512 76 120 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 15 24 512 76 120 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 15 24 512 76 120 16 16 2 18569100589280704123486863360 29710560942849126597578981376 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode186 : InwardBoxCertified 4951760157141521099596496896 29710560942849126597578981376 304 480 :=
  inwardBox_splitP inwardNode187 inwardNode188

theorem inwardNode189 : InwardBoxCertified 29710560942849126597578981376 54469361728556732095561465856 304 480 := by
  have h : (inwardTerminalNumer 12 22 256 76 120 16 512 128 4, inwardTerminalDen 128) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 12 22 256 76 120 16 512 128 4) (inwardTerminalDen 128) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 12 22 256 76 120 16 128 4 29710560942849126597578981376 54469361728556732095561465856 304 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode185 : InwardBoxCertified 4951760157141521099596496896 54469361728556732095561465856 304 480 :=
  inwardBox_splitP inwardNode186 inwardNode189

theorem inwardNode192 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 304 384 := by
  have h : (inwardTerminalNumer 11 18 128 76 96 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 11 18 128 76 96 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 11 18 128 76 96 16 32 4 54469361728556732095561465856 89131682828547379792736944128 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode193 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 304 384 := by
  have h : (inwardTerminalNumer 9 12 64 76 96 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 9 12 64 76 96 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 9 12 64 76 96 16 16 8 89131682828547379792736944128 118842243771396506390315925504 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode191 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 304 384 :=
  inwardBox_splitP inwardNode192 inwardNode193

theorem inwardNode195 : InwardBoxCertified 54469361728556732095561465856 89131682828547379792736944128 384 480 := by
  have h : (inwardTerminalNumer 11 18 128 96 120 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch5 (inwardTerminalNumer 11 18 128 96 120 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch5_ok h
  exact @inwardBox_leaf 11 18 128 96 120 16 32 4 54469361728556732095561465856 89131682828547379792736944128 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode196 : InwardBoxCertified 89131682828547379792736944128 118842243771396506390315925504 384 480 := by
  have h : (inwardTerminalNumer 9 12 64 96 120 16 512 16 4, inwardTerminalDen 16) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 9 12 64 96 120 16 512 16 4) (inwardTerminalDen 16) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 9 12 64 96 120 16 16 4 89131682828547379792736944128 118842243771396506390315925504 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode194 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 384 480 :=
  inwardBox_splitP inwardNode195 inwardNode196

theorem inwardNode190 : InwardBoxCertified 54469361728556732095561465856 118842243771396506390315925504 304 480 :=
  inwardBox_splitT inwardNode191 inwardNode194

theorem inwardNode184 : InwardBoxCertified 4951760157141521099596496896 118842243771396506390315925504 304 480 :=
  inwardBox_splitP inwardNode185 inwardNode190

theorem inwardNode200 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 304 384 := by
  have h : (inwardTerminalNumer 12 16 64 76 96 16 512 64 8, inwardTerminalDen 64) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 12 16 64 76 96 16 512 64 8) (inwardTerminalDen 64) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 12 16 64 76 96 16 64 8 118842243771396506390315925504 158456325028528675187087900672 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode202 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 304 336 := by
  have h : (inwardTerminalNumer 8 10 32 76 84 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 8 10 32 76 84 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 8 10 32 76 84 16 32 8 158456325028528675187087900672 198070406285660843983859875840 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode203 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 336 384 := by
  have h : (inwardTerminalNumer 8 10 32 84 96 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 8 10 32 84 96 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 8 10 32 84 96 16 32 8 158456325028528675187087900672 198070406285660843983859875840 336 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode201 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 304 384 :=
  inwardBox_splitT inwardNode202 inwardNode203

theorem inwardNode199 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 304 384 :=
  inwardBox_splitP inwardNode200 inwardNode201

theorem inwardNode205 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 384 480 := by
  have h : (inwardTerminalNumer 12 16 64 96 120 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 12 16 64 96 120 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 12 16 64 96 120 16 32 8 118842243771396506390315925504 158456325028528675187087900672 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode206 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 384 480 := by
  have h : (inwardTerminalNumer 8 10 32 96 120 16 512 64 8, inwardTerminalDen 64) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 8 10 32 96 120 16 512 64 8) (inwardTerminalDen 64) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 8 10 32 96 120 16 64 8 158456325028528675187087900672 198070406285660843983859875840 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode204 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 384 480 :=
  inwardBox_splitP inwardNode205 inwardNode206

theorem inwardNode198 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 304 480 :=
  inwardBox_splitT inwardNode199 inwardNode204

theorem inwardNode211 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 304 336 := by
  have h : (inwardTerminalNumer 10 12 32 76 84 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 10 12 32 76 84 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 10 12 32 76 84 16 32 16 198070406285660843983859875840 237684487542793012780631851008 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode212 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 304 336 := by
  have h : (inwardTerminalNumer 12 13 32 76 84 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 12 13 32 76 84 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 12 13 32 76 84 16 32 16 237684487542793012780631851008 257491528171359097179017838592 304 336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode210 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 304 336 :=
  inwardBox_splitP inwardNode211 inwardNode212

theorem inwardNode214 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 336 384 := by
  have h : (inwardTerminalNumer 10 12 32 84 96 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 10 12 32 84 96 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 10 12 32 84 96 16 64 16 198070406285660843983859875840 237684487542793012780631851008 336 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode215 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 336 384 := by
  have h : (inwardTerminalNumer 12 13 32 84 96 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 12 13 32 84 96 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 12 13 32 84 96 16 32 16 237684487542793012780631851008 257491528171359097179017838592 336 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode213 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 336 384 :=
  inwardBox_splitP inwardNode214 inwardNode215

theorem inwardNode209 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 304 384 :=
  inwardBox_splitT inwardNode210 inwardNode213

theorem inwardNode218 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 384 432 := by
  have h : (inwardTerminalNumer 10 12 32 96 108 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 10 12 32 96 108 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 10 12 32 96 108 16 32 8 198070406285660843983859875840 237684487542793012780631851008 384 432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode219 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 432 480 := by
  have h : (inwardTerminalNumer 10 12 32 108 120 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 10 12 32 108 120 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 10 12 32 108 120 16 32 8 198070406285660843983859875840 237684487542793012780631851008 432 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode217 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 384 480 :=
  inwardBox_splitT inwardNode218 inwardNode219

theorem inwardNode220 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 384 480 := by
  have h : (inwardTerminalNumer 12 13 32 96 120 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch6 (inwardTerminalNumer 12 13 32 96 120 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch6_ok h
  exact @inwardBox_leaf 12 13 32 96 120 16 64 16 237684487542793012780631851008 257491528171359097179017838592 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
