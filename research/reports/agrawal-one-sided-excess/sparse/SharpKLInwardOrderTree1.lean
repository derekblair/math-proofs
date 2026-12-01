import SharpKLInwardOrderTree0

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode75 : InwardOrderBoxCertified 79228162514264337593543950336 158456325028528675187087900672 152 176 :=
  inwardOrderBox_splitP orderNode76 orderNode77

theorem orderNode63 : InwardOrderBoxCertified 79228162514264337593543950336 158456325028528675187087900672 108 176 :=
  inwardOrderBox_splitT orderNode64 orderNode75

theorem orderNode57 : InwardOrderBoxCertified 44565841414273689896368472064 158456325028528675187087900672 108 176 :=
  inwardOrderBox_splitP orderNode58 orderNode63

theorem orderNode49 : InwardOrderBoxCertified 928455029464035206174343168 158456325028528675187087900672 108 176 :=
  inwardOrderBox_splitP orderNode50 orderNode57

theorem orderNode47 : InwardOrderBoxCertified 166020696663385964544 158456325028528675187087900672 108 176 :=
  inwardOrderBox_splitP orderNode48 orderNode49

theorem orderNode13 : InwardOrderBoxCertified 166020696663385964544 158456325028528675187087900672 29 176 :=
  inwardOrderBox_splitT orderNode14 orderNode47

theorem orderNode11 : InwardOrderBoxCertified 180143985094819840 158456325028528675187087900672 29 176 :=
  inwardOrderBox_splitP orderNode12 orderNode13

theorem orderNode9 : InwardOrderBoxCertified 19791209299968 158456325028528675187087900672 29 176 :=
  inwardOrderBox_splitP orderNode10 orderNode11

theorem orderNode7 : InwardOrderBoxCertified 19791209299968 158456325028528675187087900672 16 176 :=
  inwardOrderBox_splitT orderNode8 orderNode9

theorem orderNode5 : InwardOrderBoxCertified 100663296 158456325028528675187087900672 16 176 :=
  inwardOrderBox_splitP orderNode6 orderNode7

theorem orderNode3 : InwardOrderBoxCertified 8 158456325028528675187087900672 16 176 :=
  inwardOrderBox_splitP orderNode4 orderNode5

theorem orderNode79 : InwardOrderBoxCertified 8 14167099448608935641088 176 384 := by
  have h : (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 44 96 16 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 44 96 16 1024 8 2) (inwardTerminalDen 8) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 8 14167099448608935641088 633825300114114700748351602688 44 96 16 8 2 8 14167099448608935641088 176 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode82 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 176 248 := by
  have h : (inwardOrderTerminalNumer 12 2359296 536870912 44 62 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 2359296 536870912 44 62 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 2359296 536870912 44 62 16 16 2 14167099448608935641088 2785365088392105618523029504 176 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode84 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 248 384 := by
  have h : (inwardOrderTerminalNumer 12 106496 536870912 62 96 16 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 106496 536870912 62 96 16 1024 8 2) (inwardTerminalDen 8) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 106496 536870912 62 96 16 8 2 14167099448608935641088 125728285239921434169442304 248 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode85 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 248 384 := by
  have h : (inwardOrderTerminalNumer 13 288 65536 62 96 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 13 288 65536 62 96 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 13 288 65536 62 96 16 16 2 125728285239921434169442304 2785365088392105618523029504 248 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode83 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 248 384 :=
  inwardOrderBox_splitP orderNode84 orderNode85

theorem orderNode81 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 176 384 :=
  inwardOrderBox_splitT orderNode82 orderNode83

theorem orderNode90 : InwardOrderBoxCertified 2785365088392105618523029504 14855280471424563298789490688 176 248 := by
  have h : (inwardOrderTerminalNumer 9 48 2048 44 62 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 9 48 2048 44 62 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 9 48 2048 44 62 16 16 2 2785365088392105618523029504 14855280471424563298789490688 176 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode91 : InwardOrderBoxCertified 14855280471424563298789490688 27234680864278366047780732928 176 248 := by
  have h : (inwardOrderTerminalNumer 12 22 512 44 62 16 1024 16 4, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 22 512 44 62 16 1024 16 4) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 22 512 44 62 16 16 4 14855280471424563298789490688 27234680864278366047780732928 176 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode89 : InwardOrderBoxCertified 2785365088392105618523029504 27234680864278366047780732928 176 248 :=
  inwardOrderBox_splitP orderNode90 orderNode91

theorem orderNode93 : InwardOrderBoxCertified 2785365088392105618523029504 14855280471424563298789490688 248 384 := by
  have h : (inwardOrderTerminalNumer 9 48 2048 62 96 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 9 48 2048 62 96 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 9 48 2048 62 96 16 64 2 2785365088392105618523029504 14855280471424563298789490688 248 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode94 : InwardOrderBoxCertified 14855280471424563298789490688 27234680864278366047780732928 248 384 := by
  have h : (inwardOrderTerminalNumer 12 22 512 62 96 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 22 512 62 96 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 22 512 62 96 16 32 2 14855280471424563298789490688 27234680864278366047780732928 248 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode92 : InwardOrderBoxCertified 2785365088392105618523029504 27234680864278366047780732928 248 384 :=
  inwardOrderBox_splitP orderNode93 orderNode94

theorem orderNode88 : InwardOrderBoxCertified 2785365088392105618523029504 27234680864278366047780732928 176 384 :=
  inwardOrderBox_splitT orderNode89 orderNode92

theorem orderNode96 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 176 248 := by
  have h : (inwardOrderTerminalNumer 11 24 256 44 62 16 1024 128 4, inwardTerminalDen 128) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 11 24 256 44 62 16 1024 128 4) (inwardTerminalDen 128) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 11 24 256 44 62 16 128 4 27234680864278366047780732928 59421121885698253195157962752 176 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode98 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 248 304 := by
  have h : (inwardOrderTerminalNumer 11 24 256 62 76 16 1024 16 4, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 11 24 256 62 76 16 1024 16 4) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 11 24 256 62 76 16 16 4 27234680864278366047780732928 59421121885698253195157962752 248 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode99 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 304 384 := by
  have h : (inwardOrderTerminalNumer 11 24 256 76 96 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 11 24 256 76 96 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 11 24 256 76 96 16 32 4 27234680864278366047780732928 59421121885698253195157962752 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode97 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 248 384 :=
  inwardOrderBox_splitT orderNode98 orderNode99

theorem orderNode95 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 176 384 :=
  inwardOrderBox_splitT orderNode96 orderNode97

theorem orderNode87 : InwardOrderBoxCertified 2785365088392105618523029504 59421121885698253195157962752 176 384 :=
  inwardOrderBox_splitP orderNode88 orderNode95

theorem orderNode103 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 176 208 := by
  have h : (inwardOrderTerminalNumer 12 20 128 44 52 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 12 20 128 44 52 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 12 20 128 44 52 16 32 8 59421121885698253195157962752 99035203142830421991929937920 176 208
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode104 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 208 248 := by
  have h : (inwardOrderTerminalNumer 12 20 128 52 62 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 12 20 128 52 62 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 12 20 128 52 62 16 32 8 59421121885698253195157962752 99035203142830421991929937920 208 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode102 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 176 248 :=
  inwardOrderBox_splitT orderNode103 orderNode104

theorem orderNode107 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 176 208 := by
  have h : (inwardOrderTerminalNumer 10 13 64 44 52 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 10 13 64 44 52 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 10 13 64 44 52 16 32 8 99035203142830421991929937920 128745764085679548589508919296 176 208
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode108 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 176 208 := by
  have h : (inwardOrderTerminalNumer 13 16 64 44 52 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 13 16 64 44 52 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 13 16 64 44 52 16 32 16 128745764085679548589508919296 158456325028528675187087900672 176 208
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode106 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 176 208 :=
  inwardOrderBox_splitP orderNode107 orderNode108

theorem orderNode110 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 208 248 := by
  have h : (inwardOrderTerminalNumer 10 13 64 52 62 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 10 13 64 52 62 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 10 13 64 52 62 16 32 8 99035203142830421991929937920 128745764085679548589508919296 208 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode111 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 208 248 := by
  have h : (inwardOrderTerminalNumer 13 16 64 52 62 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 13 16 64 52 62 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 13 16 64 52 62 16 32 8 128745764085679548589508919296 158456325028528675187087900672 208 248
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode109 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 208 248 :=
  inwardOrderBox_splitP orderNode110 orderNode111

theorem orderNode105 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 176 248 :=
  inwardOrderBox_splitT orderNode106 orderNode109

theorem orderNode101 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 176 248 :=
  inwardOrderBox_splitP orderNode102 orderNode105

theorem orderNode114 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 248 304 := by
  have h : (inwardOrderTerminalNumer 12 20 128 62 76 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 12 20 128 62 76 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 12 20 128 62 76 16 32 4 59421121885698253195157962752 99035203142830421991929937920 248 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode115 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 304 384 := by
  have h : (inwardOrderTerminalNumer 12 20 128 76 96 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 12 20 128 76 96 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 12 20 128 76 96 16 32 4 59421121885698253195157962752 99035203142830421991929937920 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode113 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 248 384 :=
  inwardOrderBox_splitT orderNode114 orderNode115

theorem orderNode118 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 248 304 := by
  have h : (inwardOrderTerminalNumer 10 13 64 62 76 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 10 13 64 62 76 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 10 13 64 62 76 16 32 8 99035203142830421991929937920 128745764085679548589508919296 248 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode119 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 248 304 := by
  have h : (inwardOrderTerminalNumer 13 16 64 62 76 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 13 16 64 62 76 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 13 16 64 62 76 16 32 8 128745764085679548589508919296 158456325028528675187087900672 248 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode117 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 248 304 :=
  inwardOrderBox_splitP orderNode118 orderNode119

theorem orderNode121 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 304 384 := by
  have h : (inwardOrderTerminalNumer 10 13 64 76 96 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 10 13 64 76 96 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 10 13 64 76 96 16 32 4 99035203142830421991929937920 128745764085679548589508919296 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode122 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 304 384 := by
  have h : (inwardOrderTerminalNumer 13 16 64 76 96 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 13 16 64 76 96 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 13 16 64 76 96 16 32 8 128745764085679548589508919296 158456325028528675187087900672 304 384
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode120 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 304 384 :=
  inwardOrderBox_splitP orderNode121 orderNode122

theorem orderNode116 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 248 384 :=
  inwardOrderBox_splitT orderNode117 orderNode120

theorem orderNode112 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 248 384 :=
  inwardOrderBox_splitP orderNode113 orderNode116

theorem orderNode100 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 176 384 :=
  inwardOrderBox_splitT orderNode101 orderNode112

theorem orderNode86 : InwardOrderBoxCertified 2785365088392105618523029504 158456325028528675187087900672 176 384 :=
  inwardOrderBox_splitP orderNode87 orderNode100

theorem orderNode80 : InwardOrderBoxCertified 14167099448608935641088 158456325028528675187087900672 176 384 :=
  inwardOrderBox_splitP orderNode81 orderNode86

theorem orderNode78 : InwardOrderBoxCertified 8 158456325028528675187087900672 176 384 :=
  inwardOrderBox_splitP orderNode79 orderNode80

theorem orderNode2 : InwardOrderBoxCertified 8 158456325028528675187087900672 16 384 :=
  inwardOrderBox_splitT orderNode3 orderNode78

theorem orderNode125 : InwardOrderBoxCertified 8 14167099448608935641088 384 640 := by
  have h : (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 96 160 16 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 96 160 16 1024 8 2) (inwardTerminalDen 8) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 8 14167099448608935641088 633825300114114700748351602688 96 160 16 8 2 8 14167099448608935641088 384 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode128 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 384 640 := by
  have h : (inwardOrderTerminalNumer 12 106496 536870912 96 160 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 12 106496 536870912 96 160 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 12 106496 536870912 96 160 16 16 2 14167099448608935641088 125728285239921434169442304 384 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode130 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 384 640 := by
  have h : (inwardOrderTerminalNumer 13 128 65536 96 160 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch3 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch3 (inwardOrderTerminalNumer 13 128 65536 96 160 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch3_ok h
  exact @inwardOrderBox_leaf 13 128 65536 96 160 16 32 2 125728285239921434169442304 1237940039285380274899124224 384 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode131 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 384 640 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 96 160 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 8 18 4096 96 160 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 8 18 4096 96 160 16 16 2 1237940039285380274899124224 2785365088392105618523029504 384 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode129 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 384 640 :=
  inwardOrderBox_splitP orderNode130 orderNode131

theorem orderNode127 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 384 640 :=
  inwardOrderBox_splitP orderNode128 orderNode129

theorem orderNode135 : InwardOrderBoxCertified 2785365088392105618523029504 8665580274997661924293869568 384 640 := by
  have h : (inwardOrderTerminalNumer 9 28 2048 96 160 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 9 28 2048 96 160 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 9 28 2048 96 160 16 64 2 2785365088392105618523029504 8665580274997661924293869568 384 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
