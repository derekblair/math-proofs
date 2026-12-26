import SharpKLInwardOrderTree1

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode137 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 384 480 := by
  have h : (inwardOrderTerminalNumer 14 44 1024 96 120 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 14 44 1024 96 120 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 14 44 1024 96 120 16 16 2 8665580274997661924293869568 27234680864278366047780732928 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode138 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 480 640 := by
  have h : (inwardOrderTerminalNumer 14 44 1024 120 160 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 14 44 1024 120 160 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 14 44 1024 120 160 16 32 2 8665580274997661924293869568 27234680864278366047780732928 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode136 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 384 640 :=
  inwardOrderBox_splitT orderNode137 orderNode138

theorem orderNode134 : InwardOrderBoxCertified 2785365088392105618523029504 27234680864278366047780732928 384 640 :=
  inwardOrderBox_splitP orderNode135 orderNode136

theorem orderNode140 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 384 480 := by
  have h : (inwardOrderTerminalNumer 11 24 256 96 120 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 11 24 256 96 120 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 11 24 256 96 120 16 32 2 27234680864278366047780732928 59421121885698253195157962752 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode141 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 480 640 := by
  have h : (inwardOrderTerminalNumer 11 24 256 120 160 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 11 24 256 120 160 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 11 24 256 120 160 16 64 2 27234680864278366047780732928 59421121885698253195157962752 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode139 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 384 640 :=
  inwardOrderBox_splitT orderNode140 orderNode141

theorem orderNode133 : InwardOrderBoxCertified 2785365088392105618523029504 59421121885698253195157962752 384 640 :=
  inwardOrderBox_splitP orderNode134 orderNode139

theorem orderNode144 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 384 480 := by
  have h : (inwardOrderTerminalNumer 12 20 128 96 120 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 12 20 128 96 120 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 12 20 128 96 120 16 32 4 59421121885698253195157962752 99035203142830421991929937920 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode145 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 480 640 := by
  have h : (inwardOrderTerminalNumer 12 20 128 120 160 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 12 20 128 120 160 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 12 20 128 120 160 16 128 2 59421121885698253195157962752 99035203142830421991929937920 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode143 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 384 640 :=
  inwardOrderBox_splitT orderNode144 orderNode145

theorem orderNode148 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 384 480 := by
  have h : (inwardOrderTerminalNumer 10 13 64 96 120 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 10 13 64 96 120 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 10 13 64 96 120 16 32 4 99035203142830421991929937920 128745764085679548589508919296 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode149 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 384 480 := by
  have h : (inwardOrderTerminalNumer 13 16 64 96 120 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 13 16 64 96 120 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 13 16 64 96 120 16 32 4 128745764085679548589508919296 158456325028528675187087900672 384 480
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode147 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 384 480 :=
  inwardOrderBox_splitP orderNode148 orderNode149

theorem orderNode151 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 480 640 := by
  have h : (inwardOrderTerminalNumer 10 13 64 120 160 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 10 13 64 120 160 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 10 13 64 120 160 16 32 4 99035203142830421991929937920 128745764085679548589508919296 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode152 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 480 640 := by
  have h : (inwardOrderTerminalNumer 13 16 64 120 160 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 13 16 64 120 160 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 13 16 64 120 160 16 64 4 128745764085679548589508919296 158456325028528675187087900672 480 640
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode150 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 480 640 :=
  inwardOrderBox_splitP orderNode151 orderNode152

theorem orderNode146 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 384 640 :=
  inwardOrderBox_splitT orderNode147 orderNode150

theorem orderNode142 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 384 640 :=
  inwardOrderBox_splitP orderNode143 orderNode146

theorem orderNode132 : InwardOrderBoxCertified 2785365088392105618523029504 158456325028528675187087900672 384 640 :=
  inwardOrderBox_splitP orderNode133 orderNode142

theorem orderNode126 : InwardOrderBoxCertified 14167099448608935641088 158456325028528675187087900672 384 640 :=
  inwardOrderBox_splitP orderNode127 orderNode132

theorem orderNode124 : InwardOrderBoxCertified 8 158456325028528675187087900672 384 640 :=
  inwardOrderBox_splitP orderNode125 orderNode126

theorem orderNode154 : InwardOrderBoxCertified 8 14167099448608935641088 640 1024 := by
  have h : (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 160 256 16 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 160 256 16 1024 8 2) (inwardTerminalDen 8) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 8 14167099448608935641088 633825300114114700748351602688 160 256 16 8 2 8 14167099448608935641088 640 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode157 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 640 1024 := by
  have h : (inwardOrderTerminalNumer 12 106496 536870912 160 256 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 12 106496 536870912 160 256 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 12 106496 536870912 160 256 16 32 2 14167099448608935641088 125728285239921434169442304 640 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode159 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 640 1024 := by
  have h : (inwardOrderTerminalNumer 13 128 65536 160 256 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 13 128 65536 160 256 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 13 128 65536 160 256 16 64 2 125728285239921434169442304 1237940039285380274899124224 640 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode160 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 640 1024 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 160 256 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch4 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch4 (inwardOrderTerminalNumer 8 18 4096 160 256 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch4_ok h
  exact @inwardOrderBox_leaf 8 18 4096 160 256 16 32 2 1237940039285380274899124224 2785365088392105618523029504 640 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode158 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 640 1024 :=
  inwardOrderBox_splitP orderNode159 orderNode160

theorem orderNode156 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 640 1024 :=
  inwardOrderBox_splitP orderNode157 orderNode158

theorem orderNode164 : InwardOrderBoxCertified 2785365088392105618523029504 8665580274997661924293869568 640 1024 := by
  have h : (inwardOrderTerminalNumer 9 28 2048 160 256 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 9 28 2048 160 256 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 9 28 2048 160 256 16 128 2 2785365088392105618523029504 8665580274997661924293869568 640 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode166 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 640 832 := by
  have h : (inwardOrderTerminalNumer 14 44 1024 160 208 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 14 44 1024 160 208 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 14 44 1024 160 208 16 64 2 8665580274997661924293869568 27234680864278366047780732928 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode167 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 832 1024 := by
  have h : (inwardOrderTerminalNumer 14 44 1024 208 256 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 14 44 1024 208 256 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 14 44 1024 208 256 16 64 2 8665580274997661924293869568 27234680864278366047780732928 832 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode165 : InwardOrderBoxCertified 8665580274997661924293869568 27234680864278366047780732928 640 1024 :=
  inwardOrderBox_splitT orderNode166 orderNode167

theorem orderNode163 : InwardOrderBoxCertified 2785365088392105618523029504 27234680864278366047780732928 640 1024 :=
  inwardOrderBox_splitP orderNode164 orderNode165

theorem orderNode169 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 640 832 := by
  have h : (inwardOrderTerminalNumer 11 24 256 160 208 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 11 24 256 160 208 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 11 24 256 160 208 16 128 2 27234680864278366047780732928 59421121885698253195157962752 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode170 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 832 1024 := by
  have h : (inwardOrderTerminalNumer 11 24 256 208 256 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 11 24 256 208 256 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 11 24 256 208 256 16 64 2 27234680864278366047780732928 59421121885698253195157962752 832 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode168 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 640 1024 :=
  inwardOrderBox_splitT orderNode169 orderNode170

theorem orderNode162 : InwardOrderBoxCertified 2785365088392105618523029504 59421121885698253195157962752 640 1024 :=
  inwardOrderBox_splitP orderNode163 orderNode168

theorem orderNode173 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 640 832 := by
  have h : (inwardOrderTerminalNumer 12 20 128 160 208 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 12 20 128 160 208 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 12 20 128 160 208 16 64 2 59421121885698253195157962752 99035203142830421991929937920 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode174 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 832 1024 := by
  have h : (inwardOrderTerminalNumer 12 20 128 208 256 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 12 20 128 208 256 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 12 20 128 208 256 16 64 2 59421121885698253195157962752 99035203142830421991929937920 832 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode172 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 640 1024 :=
  inwardOrderBox_splitT orderNode173 orderNode174

theorem orderNode177 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 640 832 := by
  have h : (inwardOrderTerminalNumer 10 13 64 160 208 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 10 13 64 160 208 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 10 13 64 160 208 16 32 2 99035203142830421991929937920 128745764085679548589508919296 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode178 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 640 832 := by
  have h : (inwardOrderTerminalNumer 13 16 64 160 208 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 13 16 64 160 208 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 13 16 64 160 208 16 32 4 128745764085679548589508919296 158456325028528675187087900672 640 832
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode176 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 640 832 :=
  inwardOrderBox_splitP orderNode177 orderNode178

theorem orderNode180 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 832 1024 := by
  have h : (inwardOrderTerminalNumer 10 13 64 208 256 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 10 13 64 208 256 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 10 13 64 208 256 16 32 2 99035203142830421991929937920 128745764085679548589508919296 832 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode181 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 832 1024 := by
  have h : (inwardOrderTerminalNumer 13 16 64 208 256 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 13 16 64 208 256 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 13 16 64 208 256 16 32 2 128745764085679548589508919296 158456325028528675187087900672 832 1024
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode179 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 832 1024 :=
  inwardOrderBox_splitP orderNode180 orderNode181

theorem orderNode175 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 640 1024 :=
  inwardOrderBox_splitT orderNode176 orderNode179

theorem orderNode171 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 640 1024 :=
  inwardOrderBox_splitP orderNode172 orderNode175

theorem orderNode161 : InwardOrderBoxCertified 2785365088392105618523029504 158456325028528675187087900672 640 1024 :=
  inwardOrderBox_splitP orderNode162 orderNode171

theorem orderNode155 : InwardOrderBoxCertified 14167099448608935641088 158456325028528675187087900672 640 1024 :=
  inwardOrderBox_splitP orderNode156 orderNode161

theorem orderNode153 : InwardOrderBoxCertified 8 158456325028528675187087900672 640 1024 :=
  inwardOrderBox_splitP orderNode154 orderNode155

theorem orderNode123 : InwardOrderBoxCertified 8 158456325028528675187087900672 384 1024 :=
  inwardOrderBox_splitT orderNode124 orderNode153

theorem orderNode1 : InwardOrderBoxCertified 8 158456325028528675187087900672 16 1024 :=
  inwardOrderBox_splitT orderNode2 orderNode123

theorem orderNode184 : InwardOrderBoxCertified 8 14167099448608935641088 1024 2048 := by
  have h : (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 256 512 16 1024 16 2, inwardTerminalDen 16) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 256 512 16 1024 16 2) (inwardTerminalDen 16) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 8 14167099448608935641088 633825300114114700748351602688 256 512 16 16 2 8 14167099448608935641088 1024 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode188 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 1024 1536 := by
  have h : (inwardOrderTerminalNumer 12 106496 536870912 256 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 12 106496 536870912 256 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 12 106496 536870912 256 384 16 32 2 14167099448608935641088 125728285239921434169442304 1024 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode189 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 1536 2048 := by
  have h : (inwardOrderTerminalNumer 12 106496 536870912 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 12 106496 536870912 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 12 106496 536870912 384 512 16 64 2 14167099448608935641088 125728285239921434169442304 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode187 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 1024 2048 :=
  inwardOrderBox_splitT orderNode188 orderNode189

theorem orderNode193 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 1024 1280 := by
  have h : (inwardOrderTerminalNumer 13 128 65536 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 13 128 65536 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 13 128 65536 256 320 16 32 2 125728285239921434169442304 1237940039285380274899124224 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode194 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 1280 1536 := by
  have h : (inwardOrderTerminalNumer 13 128 65536 320 384 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch5 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch5 (inwardOrderTerminalNumer 13 128 65536 320 384 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch5_ok h
  exact @inwardOrderBox_leaf 13 128 65536 320 384 16 64 2 125728285239921434169442304 1237940039285380274899124224 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode192 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 1024 1536 :=
  inwardOrderBox_splitT orderNode193 orderNode194

theorem orderNode195 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 1024 1536 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 256 384 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 8 18 4096 256 384 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 8 18 4096 256 384 16 64 2 1237940039285380274899124224 2785365088392105618523029504 1024 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode191 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 1024 1536 :=
  inwardOrderBox_splitP orderNode192 orderNode195

theorem orderNode198 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 1536 2048 := by
  have h : (inwardOrderTerminalNumer 13 72 65536 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 13 72 65536 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 13 72 65536 384 512 16 64 2 125728285239921434169442304 696341272098026404630757376 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode199 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 1536 2048 := by
  have h : (inwardOrderTerminalNumer 9 16 8192 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 16 8192 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 16 8192 384 512 16 64 2 696341272098026404630757376 1237940039285380274899124224 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
