import SharpKLInwardOrderTree4

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode327 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 2560 3072 :=
  inwardOrderBox_splitP orderNode328 orderNode329

theorem orderNode323 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 2048 3072 :=
  inwardOrderBox_splitT orderNode324 orderNode327

theorem orderNode331 : InwardOrderBoxCertified 12379400392853802748991242240 19807040628566084398385987584 3072 4096 := by
  have h : (inwardOrderTerminalNumer 10 16 512 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 10 16 512 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 10 16 512 768 1024 16 128 2 12379400392853802748991242240 19807040628566084398385987584 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode332 : InwardOrderBoxCertified 19807040628566084398385987584 27234680864278366047780732928 3072 4096 := by
  have h : (inwardOrderTerminalNumer 8 11 256 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 8 11 256 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 8 11 256 768 1024 16 64 2 19807040628566084398385987584 27234680864278366047780732928 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode330 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 3072 4096 :=
  inwardOrderBox_splitP orderNode331 orderNode332

theorem orderNode322 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 2048 4096 :=
  inwardOrderBox_splitT orderNode323 orderNode330

theorem orderNode336 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 2048 2560 := by
  have h : (inwardOrderTerminalNumer 11 18 256 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 11 18 256 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 11 18 256 512 640 16 64 2 27234680864278366047780732928 44565841414273689896368472064 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode337 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 2560 3072 := by
  have h : (inwardOrderTerminalNumer 11 18 256 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 11 18 256 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 11 18 256 640 768 16 64 2 27234680864278366047780732928 44565841414273689896368472064 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode335 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 2048 3072 :=
  inwardOrderBox_splitT orderNode336 orderNode337

theorem orderNode339 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 2048 2560 := by
  have h : (inwardOrderTerminalNumer 9 12 128 512 640 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 9 12 128 512 640 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 9 12 128 512 640 16 32 2 44565841414273689896368472064 59421121885698253195157962752 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode340 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 2560 3072 := by
  have h : (inwardOrderTerminalNumer 9 12 128 640 768 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 9 12 128 640 768 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 9 12 128 640 768 16 32 2 44565841414273689896368472064 59421121885698253195157962752 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode338 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 2048 3072 :=
  inwardOrderBox_splitT orderNode339 orderNode340

theorem orderNode334 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 2048 3072 :=
  inwardOrderBox_splitP orderNode335 orderNode338

theorem orderNode343 : InwardOrderBoxCertified 27234680864278366047780732928 34662321099990647697175478272 3072 4096 := by
  have h : (inwardOrderTerminalNumer 11 14 256 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 11 14 256 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 11 14 256 768 1024 16 64 2 27234680864278366047780732928 34662321099990647697175478272 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode344 : InwardOrderBoxCertified 34662321099990647697175478272 44565841414273689896368472064 3072 4096 := by
  have h : (inwardOrderTerminalNumer 14 18 256 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 14 18 256 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 14 18 256 768 1024 16 64 2 34662321099990647697175478272 44565841414273689896368472064 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode342 : InwardOrderBoxCertified 27234680864278366047780732928 44565841414273689896368472064 3072 4096 :=
  inwardOrderBox_splitP orderNode343 orderNode344

theorem orderNode345 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 3072 4096 := by
  have h : (inwardOrderTerminalNumer 9 12 128 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 9 12 128 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 9 12 128 768 1024 16 128 2 44565841414273689896368472064 59421121885698253195157962752 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode341 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 3072 4096 :=
  inwardOrderBox_splitP orderNode342 orderNode345

theorem orderNode333 : InwardOrderBoxCertified 27234680864278366047780732928 59421121885698253195157962752 2048 4096 :=
  inwardOrderBox_splitT orderNode334 orderNode341

theorem orderNode321 : InwardOrderBoxCertified 12379400392853802748991242240 59421121885698253195157962752 2048 4096 :=
  inwardOrderBox_splitP orderNode322 orderNode333

theorem orderNode305 : InwardOrderBoxCertified 2785365088392105618523029504 59421121885698253195157962752 2048 4096 :=
  inwardOrderBox_splitP orderNode306 orderNode321

theorem orderNode350 : InwardOrderBoxCertified 59421121885698253195157962752 79228162514264337593543950336 2048 2560 := by
  have h : (inwardOrderTerminalNumer 12 16 128 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 12 16 128 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 12 16 128 512 640 16 64 2 59421121885698253195157962752 79228162514264337593543950336 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode351 : InwardOrderBoxCertified 79228162514264337593543950336 99035203142830421991929937920 2048 2560 := by
  have h : (inwardOrderTerminalNumer 8 10 64 512 640 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 8 10 64 512 640 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 8 10 64 512 640 16 32 2 79228162514264337593543950336 99035203142830421991929937920 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode349 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 2048 2560 :=
  inwardOrderBox_splitP orderNode350 orderNode351

theorem orderNode353 : InwardOrderBoxCertified 59421121885698253195157962752 79228162514264337593543950336 2560 3072 := by
  have h : (inwardOrderTerminalNumer 12 16 128 640 768 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 12 16 128 640 768 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 12 16 128 640 768 16 32 2 59421121885698253195157962752 79228162514264337593543950336 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode354 : InwardOrderBoxCertified 79228162514264337593543950336 99035203142830421991929937920 2560 3072 := by
  have h : (inwardOrderTerminalNumer 8 10 64 640 768 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 10 64 640 768 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 10 64 640 768 16 32 2 79228162514264337593543950336 99035203142830421991929937920 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode352 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 2560 3072 :=
  inwardOrderBox_splitP orderNode353 orderNode354

theorem orderNode348 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 2048 3072 :=
  inwardOrderBox_splitT orderNode349 orderNode352

theorem orderNode356 : InwardOrderBoxCertified 59421121885698253195157962752 79228162514264337593543950336 3072 4096 := by
  have h : (inwardOrderTerminalNumer 12 16 128 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 12 16 128 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 12 16 128 768 1024 16 128 2 59421121885698253195157962752 79228162514264337593543950336 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode357 : InwardOrderBoxCertified 79228162514264337593543950336 99035203142830421991929937920 3072 4096 := by
  have h : (inwardOrderTerminalNumer 8 10 64 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 10 64 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 10 64 768 1024 16 128 2 79228162514264337593543950336 99035203142830421991929937920 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode355 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 3072 4096 :=
  inwardOrderBox_splitP orderNode356 orderNode357

theorem orderNode347 : InwardOrderBoxCertified 59421121885698253195157962752 99035203142830421991929937920 2048 4096 :=
  inwardOrderBox_splitT orderNode348 orderNode355

theorem orderNode361 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 2048 2560 := by
  have h : (inwardOrderTerminalNumer 10 13 64 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 10 13 64 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 10 13 64 512 640 16 64 2 99035203142830421991929937920 128745764085679548589508919296 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode362 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 2560 3072 := by
  have h : (inwardOrderTerminalNumer 10 13 64 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 10 13 64 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 10 13 64 640 768 16 64 2 99035203142830421991929937920 128745764085679548589508919296 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode360 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 2048 3072 :=
  inwardOrderBox_splitT orderNode361 orderNode362

theorem orderNode364 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 2048 2560 := by
  have h : (inwardOrderTerminalNumer 13 16 64 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 13 16 64 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 13 16 64 512 640 16 64 2 128745764085679548589508919296 158456325028528675187087900672 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode365 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 2560 3072 := by
  have h : (inwardOrderTerminalNumer 13 16 64 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 13 16 64 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 13 16 64 640 768 16 64 2 128745764085679548589508919296 158456325028528675187087900672 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode363 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 2048 3072 :=
  inwardOrderBox_splitT orderNode364 orderNode365

theorem orderNode359 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 2048 3072 :=
  inwardOrderBox_splitP orderNode360 orderNode363

theorem orderNode368 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 3072 3584 := by
  have h : (inwardOrderTerminalNumer 10 13 64 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 10 13 64 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 10 13 64 768 896 16 64 2 99035203142830421991929937920 128745764085679548589508919296 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode369 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 3584 4096 := by
  have h : (inwardOrderTerminalNumer 10 13 64 896 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 10 13 64 896 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 10 13 64 896 1024 16 64 2 99035203142830421991929937920 128745764085679548589508919296 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode367 : InwardOrderBoxCertified 99035203142830421991929937920 128745764085679548589508919296 3072 4096 :=
  inwardOrderBox_splitT orderNode368 orderNode369

theorem orderNode371 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 3072 3584 := by
  have h : (inwardOrderTerminalNumer 13 16 64 768 896 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 13 16 64 768 896 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 13 16 64 768 896 16 32 2 128745764085679548589508919296 158456325028528675187087900672 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode372 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 3584 4096 := by
  have h : (inwardOrderTerminalNumer 13 16 64 896 1024 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 13 16 64 896 1024 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 13 16 64 896 1024 16 32 2 128745764085679548589508919296 158456325028528675187087900672 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode370 : InwardOrderBoxCertified 128745764085679548589508919296 158456325028528675187087900672 3072 4096 :=
  inwardOrderBox_splitT orderNode371 orderNode372

theorem orderNode366 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 3072 4096 :=
  inwardOrderBox_splitP orderNode367 orderNode370

theorem orderNode358 : InwardOrderBoxCertified 99035203142830421991929937920 158456325028528675187087900672 2048 4096 :=
  inwardOrderBox_splitT orderNode359 orderNode366

theorem orderNode346 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 2048 4096 :=
  inwardOrderBox_splitP orderNode347 orderNode358

theorem orderNode304 : InwardOrderBoxCertified 2785365088392105618523029504 158456325028528675187087900672 2048 4096 :=
  inwardOrderBox_splitP orderNode305 orderNode346

theorem orderNode250 : InwardOrderBoxCertified 14167099448608935641088 158456325028528675187087900672 2048 4096 :=
  inwardOrderBox_splitP orderNode251 orderNode304

theorem orderNode248 : InwardOrderBoxCertified 8 158456325028528675187087900672 2048 4096 :=
  inwardOrderBox_splitP orderNode249 orderNode250

theorem orderNode182 : InwardOrderBoxCertified 8 158456325028528675187087900672 1024 4096 :=
  inwardOrderBox_splitT orderNode183 orderNode248

theorem orderNode0 : InwardOrderBoxCertified 8 158456325028528675187087900672 16 4096 :=
  inwardOrderBox_splitT orderNode1 orderNode182

theorem orderNode377 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 16 34 := by
  have h : (inwardOrderTerminalNumer 8 16 32 16 34 64 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 16 32 16 34 64 1024 8 8) (inwardTerminalDen 8) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 16 32 16 34 64 8 8 158456325028528675187087900672 316912650057057350374175801344 16 34
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode379 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 34 60 := by
  have h : (inwardOrderTerminalNumer 8 16 32 17 30 32 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 16 32 17 30 32 1024 8 8) (inwardTerminalDen 8) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 16 32 17 30 32 8 8 158456325028528675187087900672 316912650057057350374175801344 34 60
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode382 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 60 84 := by
  have h : (inwardOrderTerminalNumer 8 16 32 30 42 32 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 16 32 30 42 32 1024 8 8) (inwardTerminalDen 8) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 16 32 30 42 32 8 8 158456325028528675187087900672 316912650057057350374175801344 60 84
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode384 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 84 104 := by
  have h : (inwardOrderTerminalNumer 8 16 32 21 26 16 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 16 32 21 26 16 1024 8 8) (inwardTerminalDen 8) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 16 32 21 26 16 8 8 158456325028528675187087900672 316912650057057350374175801344 84 104
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode389 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 104 128 := by
  have h : (inwardOrderTerminalNumer 8 10 32 26 32 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch11 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch11 (inwardOrderTerminalNumer 8 10 32 26 32 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch11_ok h
  exact @inwardOrderBox_leaf 8 10 32 26 32 16 16 8 158456325028528675187087900672 198070406285660843983859875840 104 128
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode390 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 128 152 := by
  have h : (inwardOrderTerminalNumer 8 10 32 32 38 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 8 10 32 32 38 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 8 10 32 32 38 16 64 16 158456325028528675187087900672 198070406285660843983859875840 128 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode388 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 104 152 :=
  inwardOrderBox_splitT orderNode389 orderNode390

theorem orderNode392 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 152 176 := by
  have h : (inwardOrderTerminalNumer 8 9 32 38 44 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 8 9 32 38 44 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 8 9 32 38 44 16 16 16 158456325028528675187087900672 178263365657094759585473888256 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode393 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 152 176 := by
  have h : (inwardOrderTerminalNumer 9 10 32 38 44 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch12 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch12 (inwardOrderTerminalNumer 9 10 32 38 44 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch12_ok h
  exact @inwardOrderBox_leaf 9 10 32 38 44 16 32 16 178263365657094759585473888256 198070406285660843983859875840 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode391 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 152 176 :=
  inwardOrderBox_splitP orderNode392 orderNode393

theorem orderNode387 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 104 176 :=
  inwardOrderBox_splitT orderNode388 orderNode391

end SharpKL
