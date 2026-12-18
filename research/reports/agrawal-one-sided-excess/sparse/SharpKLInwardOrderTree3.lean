import SharpKLInwardOrderTree2

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode197 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 1536 2048 :=
  inwardOrderBox_splitP orderNode198 orderNode199

theorem orderNode200 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 1536 2048 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 8 18 4096 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 8 18 4096 384 512 16 64 2 1237940039285380274899124224 2785365088392105618523029504 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode196 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 1536 2048 :=
  inwardOrderBox_splitP orderNode197 orderNode200

theorem orderNode190 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 1024 2048 :=
  inwardOrderBox_splitT orderNode191 orderNode196

theorem orderNode186 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 1024 2048 :=
  inwardOrderBox_splitP orderNode187 orderNode190

theorem orderNode205 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 1024 1536 := by
  have h : (inwardOrderTerminalNumer 9 18 2048 256 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 18 2048 256 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 18 2048 256 384 16 32 2 2785365088392105618523029504 5570730176784211237046059008 1024 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode206 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 1024 1536 := by
  have h : (inwardOrderTerminalNumer 9 20 1024 256 384 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 20 1024 256 384 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 20 1024 256 384 16 128 2 5570730176784211237046059008 12379400392853802748991242240 1024 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode204 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 1024 1536 :=
  inwardOrderBox_splitP orderNode205 orderNode206

theorem orderNode208 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 1536 2048 := by
  have h : (inwardOrderTerminalNumer 9 18 2048 384 512 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 18 2048 384 512 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 18 2048 384 512 16 32 2 2785365088392105618523029504 5570730176784211237046059008 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode209 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 1536 2048 := by
  have h : (inwardOrderTerminalNumer 9 20 1024 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 20 1024 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 20 1024 384 512 16 64 2 5570730176784211237046059008 12379400392853802748991242240 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode207 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 1536 2048 :=
  inwardOrderBox_splitP orderNode208 orderNode209

theorem orderNode203 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 1024 2048 :=
  inwardOrderBox_splitT orderNode204 orderNode207

theorem orderNode213 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 1024 1280 := by
  have h : (inwardOrderTerminalNumer 10 22 512 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 10 22 512 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 10 22 512 256 320 16 32 2 12379400392853802748991242240 27234680864278366047780732928 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode214 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 1280 1536 := by
  have h : (inwardOrderTerminalNumer 10 22 512 320 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 10 22 512 320 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 10 22 512 320 384 16 32 2 12379400392853802748991242240 27234680864278366047780732928 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode212 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 1024 1536 :=
  inwardOrderBox_splitT orderNode213 orderNode214

theorem orderNode216 : InwardOrderBoxCertified 12379400392853802748991242240 19807040628566084398385987584 1536 2048 := by
  have h : (inwardOrderTerminalNumer 10 16 512 384 512 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 10 16 512 384 512 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 10 16 512 384 512 16 32 2 12379400392853802748991242240 19807040628566084398385987584 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode217 : InwardOrderBoxCertified 19807040628566084398385987584 27234680864278366047780732928 1536 2048 := by
  have h : (inwardOrderTerminalNumer 8 11 256 384 512 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 8 11 256 384 512 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 8 11 256 384 512 16 32 2 19807040628566084398385987584 27234680864278366047780732928 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode215 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 1536 2048 :=
  inwardOrderBox_splitP orderNode216 orderNode217

theorem orderNode211 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 1024 2048 :=
  inwardOrderBox_splitT orderNode212 orderNode215

theorem orderNode221 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 1024 1280 := by
  have h : (inwardOrderTerminalNumer 11 18 256 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 11 18 256 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 11 18 256 256 320 16 32 2 27234680864278366047780732928 44565841414273689896368472064 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode222 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 1024 1280 := by
  have h : (inwardOrderTerminalNumer 9 12 128 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 12 128 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 12 128 256 320 16 32 2 44565841414273689896368472064 59421121885698253195157962752 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode220 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 1024 1280 :=
  inwardOrderBox_splitP orderNode221 orderNode222

theorem orderNode224 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 1280 1536 := by
  have h : (inwardOrderTerminalNumer 11 18 256 320 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 11 18 256 320 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 11 18 256 320 384 16 32 2 27234680864278366047780732928 44565841414273689896368472064 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode225 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 1280 1536 := by
  have h : (inwardOrderTerminalNumer 9 12 128 320 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch6 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch6 (inwardOrderTerminalNumer 9 12 128 320 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch6_ok h
  exact @inwardOrderBox_leaf 9 12 128 320 384 16 32 2 44565841414273689896368472064 59421121885698253195157962752 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode223 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 1280 1536 :=
  inwardOrderBox_splitP orderNode224 orderNode225

theorem orderNode219 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 1024 1536 :=
  inwardOrderBox_splitT orderNode220 orderNode223

theorem orderNode227 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 1536 2048 := by
  have h : (inwardOrderTerminalNumer 11 18 256 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 11 18 256 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 11 18 256 384 512 16 64 2 27234680864278366047780732928 44565841414273689896368472064 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode228 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 1536 2048 := by
  have h : (inwardOrderTerminalNumer 9 12 128 384 512 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 9 12 128 384 512 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 9 12 128 384 512 16 32 2 44565841414273689896368472064 59421121885698253195157962752 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode226 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 1536 2048 :=
  inwardOrderBox_splitP orderNode227 orderNode228

theorem orderNode218 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 1024 2048 :=
  inwardOrderBox_splitT orderNode219 orderNode226

theorem orderNode210 : InwardOrderBoxCertified 12379400392853802748991242240 59421121885698253195157962752 1024 2048 :=
  inwardOrderBox_splitP orderNode211 orderNode218

theorem orderNode202 : InwardOrderBoxCertified 2785365088392105618523029504 59421121885698253195157962752 1024 2048 :=
  inwardOrderBox_splitP orderNode203 orderNode210

theorem orderNode232 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 1024 1280 := by
  have h : (inwardOrderTerminalNumer 12 20 128 256 320 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 12 20 128 256 320 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 12 20 128 256 320 16 128 2 59421121885698253195157962752 99035203142830421991929937920 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode233 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 1280 1536 := by
  have h : (inwardOrderTerminalNumer 12 20 128 320 384 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 12 20 128 320 384 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 12 20 128 320 384 16 64 2 59421121885698253195157962752 99035203142830421991929937920 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode231 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 1024 1536 :=
  inwardOrderBox_splitT orderNode232 orderNode233

theorem orderNode235 : InwardOrderBoxCertified 59421121885698253195157962752 79228162514264337593543950336 1536 2048 := by
  have h : (inwardOrderTerminalNumer 12 16 128 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 12 16 128 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 12 16 128 384 512 16 64 2 59421121885698253195157962752 79228162514264337593543950336 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode236 : InwardOrderBoxCertified 79228162514264337593543950336 99035203142830421991929937920 1536 2048 := by
  have h : (inwardOrderTerminalNumer 8 10 64 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 8 10 64 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 8 10 64 384 512 16 64 2 79228162514264337593543950336 99035203142830421991929937920 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode234 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 1536 2048 :=
  inwardOrderBox_splitP orderNode235 orderNode236

theorem orderNode230 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 1024 2048 :=
  inwardOrderBox_splitT orderNode231 orderNode234

theorem orderNode240 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 1024 1280 := by
  have h : (inwardOrderTerminalNumer 10 13 64 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 10 13 64 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 10 13 64 256 320 16 32 2 99035203142830421991929937920 128745764085679548589508919296 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode241 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 1024 1280 := by
  have h : (inwardOrderTerminalNumer 13 16 64 256 320 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 13 16 64 256 320 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 13 16 64 256 320 16 32 2 128745764085679548589508919296 158456325028528675187087900672 1024 1280
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode239 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 1024 1280 :=
  inwardOrderBox_splitP orderNode240 orderNode241

theorem orderNode243 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 1280 1536 := by
  have h : (inwardOrderTerminalNumer 10 13 64 320 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 10 13 64 320 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 10 13 64 320 384 16 32 2 99035203142830421991929937920 128745764085679548589508919296 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode244 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 1280 1536 := by
  have h : (inwardOrderTerminalNumer 13 16 64 320 384 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 13 16 64 320 384 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 13 16 64 320 384 16 32 2 128745764085679548589508919296 158456325028528675187087900672 1280 1536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode242 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 1280 1536 :=
  inwardOrderBox_splitP orderNode243 orderNode244

theorem orderNode238 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 1024 1536 :=
  inwardOrderBox_splitT orderNode239 orderNode242

theorem orderNode246 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 1536 2048 := by
  have h : (inwardOrderTerminalNumer 10 13 64 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 10 13 64 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 10 13 64 384 512 16 64 2 99035203142830421991929937920 128745764085679548589508919296 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode247 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 1536 2048 := by
  have h : (inwardOrderTerminalNumer 13 16 64 384 512 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 13 16 64 384 512 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 13 16 64 384 512 16 64 2 128745764085679548589508919296 158456325028528675187087900672 1536 2048
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode245 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 1536 2048 :=
  inwardOrderBox_splitP orderNode246 orderNode247

theorem orderNode237 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 1024 2048 :=
  inwardOrderBox_splitT orderNode238 orderNode245

theorem orderNode229 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 1024 2048 :=
  inwardOrderBox_splitP orderNode230 orderNode237

theorem orderNode201 : InwardOrderBoxCertified 2785365088392105618523029504 158456325028528675187087900672 1024 2048 :=
  inwardOrderBox_splitP orderNode202 orderNode229

theorem orderNode185 : InwardOrderBoxCertified 14167099448608935641088 158456325028528675187087900672 1024 2048 :=
  inwardOrderBox_splitP orderNode186 orderNode201

theorem orderNode183 : InwardOrderBoxCertified 8 158456325028528675187087900672 1024 2048 :=
  inwardOrderBox_splitP orderNode184 orderNode185

theorem orderNode249 : InwardOrderBoxCertified 8 14167099448608935641088 2048 4096 := by
  have h : (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 512 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 512 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 8 14167099448608935641088 633825300114114700748351602688 512 1024 16 64 2 8 14167099448608935641088 2048 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode254 : InwardOrderBoxCertified 14167099448608935641088 12089258196146291747061760 2048 3072 := by
  have h : (inwardOrderTerminalNumer 12 10240 536870912 512 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 12 10240 536870912 512 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 12 10240 536870912 512 768 16 64 2 14167099448608935641088 12089258196146291747061760 2048 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode256 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 2048 2560 := by
  have h : (inwardOrderTerminalNumer 10 104 524288 512 640 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 10 104 524288 512 640 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 10 104 524288 512 640 16 32 2 12089258196146291747061760 125728285239921434169442304 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode257 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 2560 3072 := by
  have h : (inwardOrderTerminalNumer 10 104 524288 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch7 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch7 (inwardOrderTerminalNumer 10 104 524288 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch7_ok h
  exact @inwardOrderBox_leaf 10 104 524288 640 768 16 64 2 12089258196146291747061760 125728285239921434169442304 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode255 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 2048 3072 :=
  inwardOrderBox_splitT orderNode256 orderNode257

theorem orderNode253 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 2048 3072 :=
  inwardOrderBox_splitP orderNode254 orderNode255

theorem orderNode259 : InwardOrderBoxCertified 14167099448608935641088 12089258196146291747061760 3072 4096 := by
  have h : (inwardOrderTerminalNumer 12 10240 536870912 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 12 10240 536870912 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 12 10240 536870912 768 1024 16 128 2 14167099448608935641088 12089258196146291747061760 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode261 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 3072 3584 := by
  have h : (inwardOrderTerminalNumer 10 104 524288 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 10 104 524288 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 10 104 524288 768 896 16 64 2 12089258196146291747061760 125728285239921434169442304 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode262 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 3584 4096 := by
  have h : (inwardOrderTerminalNumer 10 104 524288 896 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 10 104 524288 896 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 10 104 524288 896 1024 16 128 2 12089258196146291747061760 125728285239921434169442304 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode260 : InwardOrderBoxCertified 12089258196146291747061760 125728285239921434169442304 3072 4096 :=
  inwardOrderBox_splitT orderNode261 orderNode262

end SharpKL
