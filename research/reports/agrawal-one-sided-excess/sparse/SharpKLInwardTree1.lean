import SharpKLInwardTree0

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode87 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 160 200 :=
  inwardBox_splitT inwardNode88 inwardNode89

theorem inwardNode83 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 160 200 :=
  inwardBox_splitP inwardNode84 inwardNode87

theorem inwardNode71 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 96 200 :=
  inwardBox_splitT inwardNode72 inwardNode83

theorem inwardNode93 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 96 136 := by
  have h : (inwardTerminalNumer 10 11 32 24 34 16 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 10 11 32 24 34 16 512 8 8) (inwardTerminalDen 8) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 10 11 32 24 34 16 8 8 198070406285660843983859875840 217877446914226928382245863424 96 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode94 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 136 160 := by
  have h : (inwardTerminalNumer 10 11 32 34 40 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 10 11 32 34 40 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 10 11 32 34 40 16 16 16 198070406285660843983859875840 217877446914226928382245863424 136 160
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode92 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 96 160 :=
  inwardBox_splitT inwardNode93 inwardNode94

theorem inwardNode96 : InwardBoxCertified 217877446914226928382245863424 316912650057057350374175801344 96 108 := by
  have h : (inwardTerminalNumer 11 16 32 24 27 16 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 11 16 32 24 27 16 512 8 8) (inwardTerminalDen 8) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 11 16 32 24 27 16 8 8 217877446914226928382245863424 316912650057057350374175801344 96 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode98 : InwardBoxCertified 217877446914226928382245863424 237684487542793012780631851008 108 160 := by
  have h : (inwardTerminalNumer 11 12 32 27 40 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 11 12 32 27 40 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 11 12 32 27 40 16 32 8 217877446914226928382245863424 237684487542793012780631851008 108 160
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode99 : InwardBoxCertified 237684487542793012780631851008 316912650057057350374175801344 108 160 := by
  have h : (inwardTerminalNumer 12 16 32 27 40 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 16 32 27 40 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 16 32 27 40 16 32 8 237684487542793012780631851008 316912650057057350374175801344 108 160
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode97 : InwardBoxCertified 217877446914226928382245863424 316912650057057350374175801344 108 160 :=
  inwardBox_splitP inwardNode98 inwardNode99

theorem inwardNode95 : InwardBoxCertified 217877446914226928382245863424 316912650057057350374175801344 96 160 :=
  inwardBox_splitT inwardNode96 inwardNode97

theorem inwardNode91 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 96 160 :=
  inwardBox_splitP inwardNode92 inwardNode95

theorem inwardNode103 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 160 184 := by
  have h : (inwardTerminalNumer 10 11 32 40 46 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 10 11 32 40 46 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 10 11 32 40 46 16 16 16 198070406285660843983859875840 217877446914226928382245863424 160 184
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode104 : InwardBoxCertified 217877446914226928382245863424 257491528171359097179017838592 160 184 := by
  have h : (inwardTerminalNumer 11 13 32 40 46 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 11 13 32 40 46 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 11 13 32 40 46 16 32 16 217877446914226928382245863424 257491528171359097179017838592 160 184
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode102 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 160 184 :=
  inwardBox_splitP inwardNode103 inwardNode104

theorem inwardNode106 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 184 200 := by
  have h : (inwardTerminalNumer 10 12 32 46 50 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 10 12 32 46 50 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 10 12 32 46 50 16 32 16 198070406285660843983859875840 237684487542793012780631851008 184 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode107 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 184 200 := by
  have h : (inwardTerminalNumer 12 13 32 46 50 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 12 13 32 46 50 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 12 13 32 46 50 16 16 16 237684487542793012780631851008 257491528171359097179017838592 184 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode105 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 184 200 :=
  inwardBox_splitP inwardNode106 inwardNode107

theorem inwardNode101 : InwardBoxCertified 198070406285660843983859875840 257491528171359097179017838592 160 200 :=
  inwardBox_splitT inwardNode102 inwardNode105

theorem inwardNode109 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 160 200 := by
  have h : (inwardTerminalNumer 13 14 32 40 50 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 13 14 32 40 50 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 13 14 32 40 50 16 32 16 257491528171359097179017838592 277298568799925181577403826176 160 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode110 : InwardBoxCertified 277298568799925181577403826176 316912650057057350374175801344 160 200 := by
  have h : (inwardTerminalNumer 14 16 32 40 50 16 512 128 8, inwardTerminalDen 128) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 14 16 32 40 50 16 512 128 8) (inwardTerminalDen 128) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 14 16 32 40 50 16 128 8 277298568799925181577403826176 316912650057057350374175801344 160 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode108 : InwardBoxCertified 257491528171359097179017838592 316912650057057350374175801344 160 200 :=
  inwardBox_splitP inwardNode109 inwardNode110

theorem inwardNode100 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 160 200 :=
  inwardBox_splitP inwardNode101 inwardNode108

theorem inwardNode90 : InwardBoxCertified 198070406285660843983859875840 316912650057057350374175801344 96 200 :=
  inwardBox_splitT inwardNode91 inwardNode100

theorem inwardNode70 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 96 200 :=
  inwardBox_splitP inwardNode71 inwardNode90

theorem inwardNode68 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 76 200 :=
  inwardBox_splitT inwardNode69 inwardNode70

theorem inwardNode58 : InwardBoxCertified 79228162514264337593543950336 316912650057057350374175801344 76 200 :=
  inwardBox_splitP inwardNode59 inwardNode68

theorem inwardNode56 : InwardBoxCertified 79228162514264337593543950336 316912650057057350374175801344 56 200 :=
  inwardBox_splitT inwardNode57 inwardNode58

theorem inwardNode38 : InwardBoxCertified 22282920707136844948184236032 316912650057057350374175801344 56 200 :=
  inwardBox_splitP inwardNode39 inwardNode56

theorem inwardNode115 : InwardBoxCertified 22282920707136844948184236032 64372882042839774294754459648 200 240 := by
  have h : (inwardTerminalNumer 9 26 256 50 60 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 9 26 256 50 60 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 9 26 256 50 60 16 32 8 22282920707136844948184236032 64372882042839774294754459648 200 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode116 : InwardBoxCertified 22282920707136844948184236032 64372882042839774294754459648 240 304 := by
  have h : (inwardTerminalNumer 9 26 256 60 76 16 512 32 4, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 9 26 256 60 76 16 512 32 4) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 9 26 256 60 76 16 32 4 22282920707136844948184236032 64372882042839774294754459648 240 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode114 : InwardBoxCertified 22282920707136844948184236032 64372882042839774294754459648 200 304 :=
  inwardBox_splitT inwardNode115 inwardNode116

theorem inwardNode118 : InwardBoxCertified 64372882042839774294754459648 99035203142830421991929937920 200 240 := by
  have h : (inwardTerminalNumer 13 20 128 50 60 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 13 20 128 50 60 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 13 20 128 50 60 16 16 8 64372882042839774294754459648 99035203142830421991929937920 200 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode119 : InwardBoxCertified 64372882042839774294754459648 99035203142830421991929937920 240 304 := by
  have h : (inwardTerminalNumer 13 20 128 60 76 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 13 20 128 60 76 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 13 20 128 60 76 16 32 8 64372882042839774294754459648 99035203142830421991929937920 240 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode117 : InwardBoxCertified 64372882042839774294754459648 99035203142830421991929937920 200 304 :=
  inwardBox_splitT inwardNode118 inwardNode119

theorem inwardNode113 : InwardBoxCertified 22282920707136844948184236032 99035203142830421991929937920 200 304 :=
  inwardBox_splitP inwardNode114 inwardNode117

theorem inwardNode122 : InwardBoxCertified 99035203142830421991929937920 128745764085679548589508919296 200 240 := by
  have h : (inwardTerminalNumer 10 13 64 50 60 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 10 13 64 50 60 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 10 13 64 50 60 16 16 16 99035203142830421991929937920 128745764085679548589508919296 200 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode123 : InwardBoxCertified 128745764085679548589508919296 158456325028528675187087900672 200 240 := by
  have h : (inwardTerminalNumer 13 16 64 50 60 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 13 16 64 50 60 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 13 16 64 50 60 16 32 16 128745764085679548589508919296 158456325028528675187087900672 200 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode121 : InwardBoxCertified 99035203142830421991929937920 158456325028528675187087900672 200 240 :=
  inwardBox_splitP inwardNode122 inwardNode123

theorem inwardNode125 : InwardBoxCertified 99035203142830421991929937920 128745764085679548589508919296 240 304 := by
  have h : (inwardTerminalNumer 10 13 64 60 76 16 512 32 8, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 10 13 64 60 76 16 512 32 8) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 10 13 64 60 76 16 32 8 99035203142830421991929937920 128745764085679548589508919296 240 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode126 : InwardBoxCertified 128745764085679548589508919296 158456325028528675187087900672 240 304 := by
  have h : (inwardTerminalNumer 13 16 64 60 76 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 13 16 64 60 76 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 13 16 64 60 76 16 32 16 128745764085679548589508919296 158456325028528675187087900672 240 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode124 : InwardBoxCertified 99035203142830421991929937920 158456325028528675187087900672 240 304 :=
  inwardBox_splitP inwardNode125 inwardNode126

theorem inwardNode120 : InwardBoxCertified 99035203142830421991929937920 158456325028528675187087900672 200 304 :=
  inwardBox_splitT inwardNode121 inwardNode124

theorem inwardNode112 : InwardBoxCertified 22282920707136844948184236032 158456325028528675187087900672 200 304 :=
  inwardBox_splitP inwardNode113 inwardNode120

theorem inwardNode131 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 200 216 := by
  have h : (inwardTerminalNumer 8 10 32 50 54 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 8 10 32 50 54 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 8 10 32 50 54 16 32 16 158456325028528675187087900672 198070406285660843983859875840 200 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode132 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 216 240 := by
  have h : (inwardTerminalNumer 8 10 32 54 60 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch3 (inwardTerminalNumer 8 10 32 54 60 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch3_ok h
  exact @inwardBox_leaf 8 10 32 54 60 16 32 16 158456325028528675187087900672 198070406285660843983859875840 216 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode130 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 200 240 :=
  inwardBox_splitT inwardNode131 inwardNode132

theorem inwardNode134 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 200 216 := by
  have h : (inwardTerminalNumer 10 12 32 50 54 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 10 12 32 50 54 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 10 12 32 50 54 16 32 16 198070406285660843983859875840 237684487542793012780631851008 200 216
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode135 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 216 240 := by
  have h : (inwardTerminalNumer 10 12 32 54 60 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 10 12 32 54 60 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 10 12 32 54 60 16 64 16 198070406285660843983859875840 237684487542793012780631851008 216 240
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode133 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 200 240 :=
  inwardBox_splitT inwardNode134 inwardNode135

theorem inwardNode129 : InwardBoxCertified 158456325028528675187087900672 237684487542793012780631851008 200 240 :=
  inwardBox_splitP inwardNode130 inwardNode133

theorem inwardNode138 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 240 272 := by
  have h : (inwardTerminalNumer 8 10 32 60 68 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 8 10 32 60 68 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 8 10 32 60 68 16 32 16 158456325028528675187087900672 198070406285660843983859875840 240 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode139 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 272 304 := by
  have h : (inwardTerminalNumer 8 10 32 68 76 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 8 10 32 68 76 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 8 10 32 68 76 16 32 16 158456325028528675187087900672 198070406285660843983859875840 272 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode137 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 240 304 :=
  inwardBox_splitT inwardNode138 inwardNode139

theorem inwardNode142 : InwardBoxCertified 198070406285660843983859875840 217877446914226928382245863424 240 272 := by
  have h : (inwardTerminalNumer 10 11 32 60 68 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 10 11 32 60 68 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 10 11 32 60 68 16 16 16 198070406285660843983859875840 217877446914226928382245863424 240 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode143 : InwardBoxCertified 217877446914226928382245863424 237684487542793012780631851008 240 272 := by
  have h : (inwardTerminalNumer 11 12 32 60 68 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 11 12 32 60 68 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 11 12 32 60 68 16 32 16 217877446914226928382245863424 237684487542793012780631851008 240 272
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode141 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 240 272 :=
  inwardBox_splitP inwardNode142 inwardNode143

theorem inwardNode144 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 272 304 := by
  have h : (inwardTerminalNumer 10 12 32 68 76 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 10 12 32 68 76 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 10 12 32 68 76 16 64 16 198070406285660843983859875840 237684487542793012780631851008 272 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode140 : InwardBoxCertified 198070406285660843983859875840 237684487542793012780631851008 240 304 :=
  inwardBox_splitT inwardNode141 inwardNode144

theorem inwardNode136 : InwardBoxCertified 158456325028528675187087900672 237684487542793012780631851008 240 304 :=
  inwardBox_splitP inwardNode137 inwardNode140

theorem inwardNode128 : InwardBoxCertified 158456325028528675187087900672 237684487542793012780631851008 200 304 :=
  inwardBox_splitT inwardNode129 inwardNode136

theorem inwardNode149 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 200 224 := by
  have h : (inwardTerminalNumer 12 13 32 50 56 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 12 13 32 50 56 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 12 13 32 50 56 16 32 16 237684487542793012780631851008 257491528171359097179017838592 200 224
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode150 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 200 224 := by
  have h : (inwardTerminalNumer 13 14 32 50 56 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 13 14 32 50 56 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 13 14 32 50 56 16 32 16 257491528171359097179017838592 277298568799925181577403826176 200 224
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode148 : InwardBoxCertified 237684487542793012780631851008 277298568799925181577403826176 200 224 :=
  inwardBox_splitP inwardNode149 inwardNode150

theorem inwardNode152 : InwardBoxCertified 237684487542793012780631851008 257491528171359097179017838592 224 256 := by
  have h : (inwardTerminalNumer 12 13 32 56 64 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 12 13 32 56 64 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 12 13 32 56 64 16 32 16 237684487542793012780631851008 257491528171359097179017838592 224 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode153 : InwardBoxCertified 257491528171359097179017838592 277298568799925181577403826176 224 256 := by
  have h : (inwardTerminalNumer 13 14 32 56 64 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 13 14 32 56 64 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 13 14 32 56 64 16 64 16 257491528171359097179017838592 277298568799925181577403826176 224 256
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode151 : InwardBoxCertified 237684487542793012780631851008 277298568799925181577403826176 224 256 :=
  inwardBox_splitP inwardNode152 inwardNode153

theorem inwardNode147 : InwardBoxCertified 237684487542793012780631851008 277298568799925181577403826176 200 256 :=
  inwardBox_splitT inwardNode148 inwardNode151

theorem inwardNode156 : InwardBoxCertified 277298568799925181577403826176 297105609428491265975789813760 200 224 := by
  have h : (inwardTerminalNumer 14 15 32 50 56 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 14 15 32 50 56 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 14 15 32 50 56 16 32 16 277298568799925181577403826176 297105609428491265975789813760 200 224
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode157 : InwardBoxCertified 297105609428491265975789813760 316912650057057350374175801344 200 224 := by
  have h : (inwardTerminalNumer 15 16 32 50 56 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch4 (inwardTerminalNumer 15 16 32 50 56 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch4_ok h
  exact @inwardBox_leaf 15 16 32 50 56 16 16 16 297105609428491265975789813760 316912650057057350374175801344 200 224
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
