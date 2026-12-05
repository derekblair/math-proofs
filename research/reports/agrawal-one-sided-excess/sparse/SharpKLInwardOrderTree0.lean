import SharpKLInwardOrderCoverBase
import SharpKLInwardOrderLeaves0
import SharpKLInwardOrderLeaves1
import SharpKLInwardOrderLeaves2
import SharpKLInwardOrderLeaves3
import SharpKLInwardOrderLeaves4
import SharpKLInwardOrderLeaves5

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode4 : InwardOrderBoxCertified 8 100663296 16 176 := by
  have h : (inwardOrderTerminalNumer 8 100663296 633825300114114700748351602688 16 176 64 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 8 100663296 633825300114114700748351602688 16 176 64 1024 8 2) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 8 100663296 633825300114114700748351602688 16 176 64 8 2 8 100663296 16 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode6 : InwardOrderBoxCertified 100663296 19791209299968 16 176 := by
  have h : (inwardOrderTerminalNumer 12 2359296 75557863725914323419136 16 176 64 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 12 2359296 75557863725914323419136 16 176 64 1024 8 2) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 12 2359296 75557863725914323419136 16 176 64 8 2 100663296 19791209299968 16 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode8 : InwardOrderBoxCertified 19791209299968 158456325028528675187087900672 16 29 := by
  have h : (inwardOrderTerminalNumer 9 72057594037927936 288230376151711744 16 29 64 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 9 72057594037927936 288230376151711744 16 29 64 1024 8 8) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 9 72057594037927936 288230376151711744 16 29 64 8 8 19791209299968 158456325028528675187087900672 16 29
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode10 : InwardOrderBoxCertified 19791209299968 180143985094819840 29 176 := by
  have h : (inwardOrderTerminalNumer 9 81920 288230376151711744 29 176 64 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 9 81920 288230376151711744 29 176 64 1024 8 2) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 9 81920 288230376151711744 29 176 64 8 2 19791209299968 180143985094819840 29 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode12 : InwardOrderBoxCertified 180143985094819840 166020696663385964544 29 176 := by
  have h : (inwardOrderTerminalNumer 10 9216 35184372088832 29 176 64 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 10 9216 35184372088832 29 176 64 1024 8 2) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 10 9216 35184372088832 29 176 64 8 2 180143985094819840 166020696663385964544 29 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode16 : InwardOrderBoxCertified 166020696663385964544 928455029464035206174343168 29 56 := by
  have h : (inwardOrderTerminalNumer 9 50331648 34359738368 29 56 64 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 9 50331648 34359738368 29 56 64 1024 16 8) (inwardTerminalDen 16) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 9 50331648 34359738368 29 56 64 16 8 166020696663385964544 928455029464035206174343168 29 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode17 : InwardOrderBoxCertified 166020696663385964544 928455029464035206174343168 56 108 := by
  have h : (inwardOrderTerminalNumer 9 50331648 34359738368 28 54 32 1024 16 4, inwardTerminalDen 16) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 9 50331648 34359738368 28 54 32 1024 16 4) (inwardTerminalDen 16) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 9 50331648 34359738368 28 54 32 16 4 166020696663385964544 928455029464035206174343168 56 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode15 : InwardOrderBoxCertified 166020696663385964544 928455029464035206174343168 29 108 :=
  inwardOrderBox_splitT orderNode16 orderNode17

theorem orderNode19 : InwardOrderBoxCertified 928455029464035206174343168 158456325028528675187087900672 29 40 := by
  have h : (inwardOrderTerminalNumer 12 2048 8192 29 40 64 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 12 2048 8192 29 40 64 1024 8 8) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 12 2048 8192 29 40 64 8 8 928455029464035206174343168 158456325028528675187087900672 29 40
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode22 : InwardOrderBoxCertified 928455029464035206174343168 12379400392853802748991242240 40 62 := by
  have h : (inwardOrderTerminalNumer 12 160 8192 20 31 32 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 12 160 8192 20 31 32 1024 32 8) (inwardTerminalDen 32) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 12 160 8192 20 31 32 32 8 928455029464035206174343168 12379400392853802748991242240 40 62
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode24 : InwardOrderBoxCertified 928455029464035206174343168 12379400392853802748991242240 62 84 := by
  have h : (inwardOrderTerminalNumer 12 160 8192 31 42 32 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 12 160 8192 31 42 32 1024 16 8) (inwardTerminalDen 16) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 12 160 8192 31 42 32 16 8 928455029464035206174343168 12379400392853802748991242240 62 84
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode25 : InwardOrderBoxCertified 928455029464035206174343168 12379400392853802748991242240 84 108 := by
  have h : (inwardOrderTerminalNumer 12 160 8192 21 27 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 12 160 8192 21 27 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 12 160 8192 21 27 16 16 8 928455029464035206174343168 12379400392853802748991242240 84 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode23 : InwardOrderBoxCertified 928455029464035206174343168 12379400392853802748991242240 62 108 :=
  inwardOrderBox_splitT orderNode24 orderNode25

theorem orderNode21 : InwardOrderBoxCertified 928455029464035206174343168 12379400392853802748991242240 40 108 :=
  inwardOrderBox_splitT orderNode22 orderNode23

theorem orderNode27 : InwardOrderBoxCertified 12379400392853802748991242240 158456325028528675187087900672 40 50 := by
  have h : (inwardOrderTerminalNumer 10 128 512 20 25 32 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 10 128 512 20 25 32 1024 8 8) (inwardTerminalDen 8) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 10 128 512 20 25 32 8 8 12379400392853802748991242240 158456325028528675187087900672 40 50
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode30 : InwardOrderBoxCertified 12379400392853802748991242240 44565841414273689896368472064 50 72 := by
  have h : (inwardOrderTerminalNumer 10 36 512 25 36 32 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 10 36 512 25 36 32 1024 32 8) (inwardTerminalDen 32) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 10 36 512 25 36 32 32 8 12379400392853802748991242240 44565841414273689896368472064 50 72
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode32 : InwardOrderBoxCertified 12379400392853802748991242240 44565841414273689896368472064 72 88 := by
  have h : (inwardOrderTerminalNumer 10 36 512 18 22 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 10 36 512 18 22 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 10 36 512 18 22 16 16 8 12379400392853802748991242240 44565841414273689896368472064 72 88
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode33 : InwardOrderBoxCertified 12379400392853802748991242240 44565841414273689896368472064 88 108 := by
  have h : (inwardOrderTerminalNumer 10 36 512 22 27 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 10 36 512 22 27 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 10 36 512 22 27 16 32 8 12379400392853802748991242240 44565841414273689896368472064 88 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode31 : InwardOrderBoxCertified 12379400392853802748991242240 44565841414273689896368472064 72 108 :=
  inwardOrderBox_splitT orderNode32 orderNode33

theorem orderNode29 : InwardOrderBoxCertified 12379400392853802748991242240 44565841414273689896368472064 50 108 :=
  inwardOrderBox_splitT orderNode30 orderNode31

theorem orderNode36 : InwardOrderBoxCertified 44565841414273689896368472064 59421121885698253195157962752 50 88 := by
  have h : (inwardOrderTerminalNumer 9 12 128 25 44 32 1024 128 8, inwardTerminalDen 128) ∈ orderLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch0 (inwardOrderTerminalNumer 9 12 128 25 44 32 1024 128 8) (inwardTerminalDen 128) orderLeafBatch0_ok h
  exact @inwardOrderBox_leaf 9 12 128 25 44 32 128 8 44565841414273689896368472064 59421121885698253195157962752 50 88
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode38 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 50 56 := by
  have h : (inwardOrderTerminalNumer 12 32 128 25 28 32 1024 8 8, inwardTerminalDen 8) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 12 32 128 25 28 32 1024 8 8) (inwardTerminalDen 8) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 12 32 128 25 28 32 8 8 59421121885698253195157962752 158456325028528675187087900672 50 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode40 : InwardOrderBoxCertified 59421121885698253195157962752 74276402357122816493947453440 56 88 := by
  have h : (inwardOrderTerminalNumer 12 15 128 28 44 32 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 12 15 128 28 44 32 1024 16 8) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 12 15 128 28 44 32 16 8 59421121885698253195157962752 74276402357122816493947453440 56 88
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode41 : InwardOrderBoxCertified 74276402357122816493947453440 158456325028528675187087900672 56 88 := by
  have h : (inwardOrderTerminalNumer 15 32 128 28 44 32 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 15 32 128 28 44 32 1024 32 8) (inwardTerminalDen 32) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 15 32 128 28 44 32 32 8 74276402357122816493947453440 158456325028528675187087900672 56 88
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode39 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 56 88 :=
  inwardOrderBox_splitP orderNode40 orderNode41

theorem orderNode37 : InwardOrderBoxCertified 59421121885698253195157962752 158456325028528675187087900672 50 88 :=
  inwardOrderBox_splitT orderNode38 orderNode39

theorem orderNode35 : InwardOrderBoxCertified 44565841414273689896368472064 158456325028528675187087900672 50 88 :=
  inwardOrderBox_splitP orderNode36 orderNode37

theorem orderNode43 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 88 108 := by
  have h : (inwardOrderTerminalNumer 9 16 128 22 27 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 9 16 128 22 27 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 9 16 128 22 27 16 32 8 44565841414273689896368472064 79228162514264337593543950336 88 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode45 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 88 108 := by
  have h : (inwardOrderTerminalNumer 8 12 64 22 27 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 8 12 64 22 27 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 8 12 64 22 27 16 32 16 79228162514264337593543950336 118842243771396506390315925504 88 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode46 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 88 108 := by
  have h : (inwardOrderTerminalNumer 12 16 64 22 27 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 12 16 64 22 27 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 12 16 64 22 27 16 16 8 118842243771396506390315925504 158456325028528675187087900672 88 108
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode44 : InwardOrderBoxCertified 79228162514264337593543950336 158456325028528675187087900672 88 108 :=
  inwardOrderBox_splitP orderNode45 orderNode46

theorem orderNode42 : InwardOrderBoxCertified 44565841414273689896368472064 158456325028528675187087900672 88 108 :=
  inwardOrderBox_splitP orderNode43 orderNode44

theorem orderNode34 : InwardOrderBoxCertified 44565841414273689896368472064 158456325028528675187087900672 50 108 :=
  inwardOrderBox_splitT orderNode35 orderNode42

theorem orderNode28 : InwardOrderBoxCertified 12379400392853802748991242240 158456325028528675187087900672 50 108 :=
  inwardOrderBox_splitP orderNode29 orderNode34

theorem orderNode26 : InwardOrderBoxCertified 12379400392853802748991242240 158456325028528675187087900672 40 108 :=
  inwardOrderBox_splitT orderNode27 orderNode28

theorem orderNode20 : InwardOrderBoxCertified 928455029464035206174343168 158456325028528675187087900672 40 108 :=
  inwardOrderBox_splitP orderNode21 orderNode26

theorem orderNode18 : InwardOrderBoxCertified 928455029464035206174343168 158456325028528675187087900672 29 108 :=
  inwardOrderBox_splitT orderNode19 orderNode20

theorem orderNode14 : InwardOrderBoxCertified 166020696663385964544 158456325028528675187087900672 29 108 :=
  inwardOrderBox_splitP orderNode15 orderNode18

theorem orderNode48 : InwardOrderBoxCertified 166020696663385964544 928455029464035206174343168 108 176 := by
  have h : (inwardOrderTerminalNumer 9 50331648 34359738368 27 44 16 1024 8 2, inwardTerminalDen 8) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 9 50331648 34359738368 27 44 16 1024 8 2) (inwardTerminalDen 8) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 9 50331648 34359738368 27 44 16 8 2 166020696663385964544 928455029464035206174343168 108 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode52 : InwardOrderBoxCertified 928455029464035206174343168 7427640235712281649394745344 108 176 := by
  have h : (inwardOrderTerminalNumer 12 96 8192 27 44 16 1024 16 4, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 12 96 8192 27 44 16 1024 16 4) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 12 96 8192 27 44 16 16 4 928455029464035206174343168 7427640235712281649394745344 108 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode53 : InwardOrderBoxCertified 7427640235712281649394745344 16093220510709943573688614912 108 176 := by
  have h : (inwardOrderTerminalNumer 12 26 1024 27 44 16 1024 16 4, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 12 26 1024 27 44 16 1024 16 4) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 12 26 1024 27 44 16 16 4 7427640235712281649394745344 16093220510709943573688614912 108 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode51 : InwardOrderBoxCertified 928455029464035206174343168 16093220510709943573688614912 108 176 :=
  inwardOrderBox_splitP orderNode52 orderNode53

theorem orderNode55 : InwardOrderBoxCertified 16093220510709943573688614912 44565841414273689896368472064 108 128 := by
  have h : (inwardOrderTerminalNumer 13 36 512 27 32 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 13 36 512 27 32 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 13 36 512 27 32 16 16 8 16093220510709943573688614912 44565841414273689896368472064 108 128
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode56 : InwardOrderBoxCertified 16093220510709943573688614912 44565841414273689896368472064 128 176 := by
  have h : (inwardOrderTerminalNumer 13 36 512 32 44 16 1024 64 8, inwardTerminalDen 64) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 13 36 512 32 44 16 1024 64 8) (inwardTerminalDen 64) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 13 36 512 32 44 16 64 8 16093220510709943573688614912 44565841414273689896368472064 128 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode54 : InwardOrderBoxCertified 16093220510709943573688614912 44565841414273689896368472064 108 176 :=
  inwardOrderBox_splitT orderNode55 orderNode56

theorem orderNode50 : InwardOrderBoxCertified 928455029464035206174343168 44565841414273689896368472064 108 176 :=
  inwardOrderBox_splitP orderNode51 orderNode54

theorem orderNode59 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 108 128 := by
  have h : (inwardOrderTerminalNumer 9 16 128 27 32 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 9 16 128 27 32 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 9 16 128 27 32 16 16 8 44565841414273689896368472064 79228162514264337593543950336 108 128
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode61 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 128 152 := by
  have h : (inwardOrderTerminalNumer 9 16 128 32 38 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 9 16 128 32 38 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 9 16 128 32 38 16 32 8 44565841414273689896368472064 79228162514264337593543950336 128 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode62 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 152 176 := by
  have h : (inwardOrderTerminalNumer 9 16 128 38 44 16 1024 16 8, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 9 16 128 38 44 16 1024 16 8) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 9 16 128 38 44 16 16 8 44565841414273689896368472064 79228162514264337593543950336 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode60 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 128 176 :=
  inwardOrderBox_splitT orderNode61 orderNode62

theorem orderNode58 : InwardOrderBoxCertified 44565841414273689896368472064 79228162514264337593543950336 108 176 :=
  inwardOrderBox_splitT orderNode59 orderNode60

theorem orderNode66 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 108 124 := by
  have h : (inwardOrderTerminalNumer 8 12 64 27 31 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 8 12 64 27 31 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 8 12 64 27 31 16 16 16 79228162514264337593543950336 118842243771396506390315925504 108 124
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode68 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 124 136 := by
  have h : (inwardOrderTerminalNumer 8 12 64 31 34 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch1 (inwardOrderTerminalNumer 8 12 64 31 34 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch1_ok h
  exact @inwardOrderBox_leaf 8 12 64 31 34 16 16 16 79228162514264337593543950336 118842243771396506390315925504 124 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode69 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 136 152 := by
  have h : (inwardOrderTerminalNumer 8 12 64 34 38 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 8 12 64 34 38 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 8 12 64 34 38 16 16 16 79228162514264337593543950336 118842243771396506390315925504 136 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode67 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 124 152 :=
  inwardOrderBox_splitT orderNode68 orderNode69

theorem orderNode65 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 108 152 :=
  inwardOrderBox_splitT orderNode66 orderNode67

theorem orderNode72 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 108 124 := by
  have h : (inwardOrderTerminalNumer 12 16 64 27 31 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 16 64 27 31 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 16 64 27 31 16 16 16 118842243771396506390315925504 158456325028528675187087900672 108 124
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode73 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 124 136 := by
  have h : (inwardOrderTerminalNumer 12 16 64 31 34 16 1024 16 16, inwardTerminalDen 16) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 16 64 31 34 16 1024 16 16) (inwardTerminalDen 16) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 16 64 31 34 16 16 16 118842243771396506390315925504 158456325028528675187087900672 124 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode71 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 108 136 :=
  inwardOrderBox_splitT orderNode72 orderNode73

theorem orderNode74 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 136 152 := by
  have h : (inwardOrderTerminalNumer 12 16 64 34 38 16 1024 32 16, inwardTerminalDen 32) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 16 64 34 38 16 1024 32 16) (inwardTerminalDen 32) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 16 64 34 38 16 32 16 118842243771396506390315925504 158456325028528675187087900672 136 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode70 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 108 152 :=
  inwardOrderBox_splitT orderNode71 orderNode74

theorem orderNode64 : InwardOrderBoxCertified 79228162514264337593543950336 158456325028528675187087900672 108 152 :=
  inwardOrderBox_splitP orderNode65 orderNode70

theorem orderNode76 : InwardOrderBoxCertified 79228162514264337593543950336 118842243771396506390315925504 152 176 := by
  have h : (inwardOrderTerminalNumer 8 12 64 38 44 16 1024 32 8, inwardTerminalDen 32) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 8 12 64 38 44 16 1024 32 8) (inwardTerminalDen 32) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 8 12 64 38 44 16 32 8 79228162514264337593543950336 118842243771396506390315925504 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode77 : InwardOrderBoxCertified 118842243771396506390315925504 158456325028528675187087900672 152 176 := by
  have h : (inwardOrderTerminalNumer 12 16 64 38 44 16 1024 64 16, inwardTerminalDen 64) ∈ orderLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch2 (inwardOrderTerminalNumer 12 16 64 38 44 16 1024 64 16) (inwardTerminalDen 64) orderLeafBatch2_ok h
  exact @inwardOrderBox_leaf 12 16 64 38 44 16 64 16 118842243771396506390315925504 158456325028528675187087900672 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
