import SharpKLInwardCoverBase
import SharpKLInwardLeafProbe

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem inwardNode4 : InwardBoxCertified 8 117440512 16 304 := by
  have h : (inwardTerminalNumer 8 117440512 633825300114114700748351602688 16 304 64 512 16 1, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 8 117440512 633825300114114700748351602688 16 304 64 512 16 1) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 8 117440512 633825300114114700748351602688 16 304 64 16 1 8 117440512 16 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode6 : InwardBoxCertified 117440512 316912650057057350374175801344 16 32 := by
  have h : (inwardTerminalNumer 14 37778931862957161709568 75557863725914323419136 16 32 64 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 14 37778931862957161709568 75557863725914323419136 16 32 64 512 8 8) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 14 37778931862957161709568 75557863725914323419136 16 32 64 8 8 117440512 316912650057057350374175801344 16 32
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode8 : InwardBoxCertified 117440512 26388279066624 32 304 := by
  have h : (inwardTerminalNumer 14 3145728 75557863725914323419136 16 152 32 512 8 2, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 14 3145728 75557863725914323419136 16 152 32 512 8 2) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 14 3145728 75557863725914323419136 16 152 32 8 2 117440512 26388279066624 32 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode10 : InwardBoxCertified 26388279066624 270215977642229760 32 304 := by
  have h : (inwardTerminalNumer 12 122880 288230376151711744 16 152 32 512 8 64, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 12 122880 288230376151711744 16 152 32 512 8 64) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 12 122880 288230376151711744 16 152 32 8 64 26388279066624 270215977642229760 32 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode12 : InwardBoxCertified 270215977642229760 276701161105643274240 32 304 := by
  have h : (inwardTerminalNumer 15 15360 35184372088832 16 152 32 512 32 128, inwardTerminalDen 32) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 15 15360 35184372088832 16 152 32 512 32 128) (inwardTerminalDen 32) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 15 15360 35184372088832 16 152 32 32 128 270215977642229760 276701161105643274240 32 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode16 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 32 56 := by
  have h : (inwardTerminalNumer 15 92274688 34359738368 16 28 32 512 8 64, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 15 92274688 34359738368 16 28 32 512 8 64) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 15 92274688 34359738368 16 28 32 8 64 276701161105643274240 1702167554017397877986295808 32 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode17 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 56 100 := by
  have h : (inwardTerminalNumer 15 92274688 34359738368 28 50 32 512 16 32, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 15 92274688 34359738368 28 50 32 512 16 32) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 15 92274688 34359738368 28 50 32 16 32 276701161105643274240 1702167554017397877986295808 56 100
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode15 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 32 100 :=
  inwardBox_splitT inwardNode16 inwardNode17

theorem inwardNode19 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 100 176 := by
  have h : (inwardTerminalNumer 15 92274688 34359738368 25 44 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 15 92274688 34359738368 25 44 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 15 92274688 34359738368 25 44 16 16 8 276701161105643274240 1702167554017397877986295808 100 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode20 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 176 304 := by
  have h : (inwardTerminalNumer 15 92274688 34359738368 44 76 16 512 16 2, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 15 92274688 34359738368 44 76 16 512 16 2) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 15 92274688 34359738368 44 76 16 16 2 276701161105643274240 1702167554017397877986295808 176 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode18 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 100 304 :=
  inwardBox_splitT inwardNode19 inwardNode20

theorem inwardNode14 : InwardBoxCertified 276701161105643274240 1702167554017397877986295808 32 304 :=
  inwardBox_splitT inwardNode15 inwardNode18

theorem inwardNode23 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 32 56 := by
  have h : (inwardTerminalNumer 11 144 4096 16 28 32 512 8 16, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 11 144 4096 16 28 32 512 8 16) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 11 144 4096 16 28 32 8 16 1702167554017397877986295808 22282920707136844948184236032 32 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode24 : InwardBoxCertified 22282920707136844948184236032 316912650057057350374175801344 32 56 := by
  have h : (inwardTerminalNumer 9 128 256 16 28 32 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 9 128 256 16 28 32 512 8 8) (inwardTerminalDen 8) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 9 128 256 16 28 32 8 8 22282920707136844948184236032 316912650057057350374175801344 32 56
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode22 : InwardBoxCertified 1702167554017397877986295808 316912650057057350374175801344 32 56 :=
  inwardBox_splitP inwardNode23 inwardNode24

theorem inwardNode28 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 56 84 := by
  have h : (inwardTerminalNumer 11 144 4096 28 42 32 512 64 32, inwardTerminalDen 64) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 11 144 4096 28 42 32 512 64 32) (inwardTerminalDen 64) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 11 144 4096 28 42 32 64 32 1702167554017397877986295808 22282920707136844948184236032 56 84
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode29 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 84 124 := by
  have h : (inwardTerminalNumer 11 144 4096 21 31 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 11 144 4096 21 31 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 11 144 4096 21 31 16 64 16 1702167554017397877986295808 22282920707136844948184236032 84 124
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode27 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 56 124 :=
  inwardBox_splitT inwardNode28 inwardNode29

theorem inwardNode32 : InwardBoxCertified 1702167554017397877986295808 11141460353568422474092118016 124 200 := by
  have h : (inwardTerminalNumer 11 72 4096 31 50 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 11 72 4096 31 50 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 11 72 4096 31 50 16 16 8 1702167554017397877986295808 11141460353568422474092118016 124 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode33 : InwardBoxCertified 11141460353568422474092118016 22282920707136844948184236032 124 200 := by
  have h : (inwardTerminalNumer 9 18 512 31 50 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 9 18 512 31 50 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 9 18 512 31 50 16 16 8 11141460353568422474092118016 22282920707136844948184236032 124 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode31 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 124 200 :=
  inwardBox_splitP inwardNode32 inwardNode33

theorem inwardNode35 : InwardBoxCertified 1702167554017397877986295808 11141460353568422474092118016 200 304 := by
  have h : (inwardTerminalNumer 11 72 4096 50 76 16 512 16 4, inwardTerminalDen 16) ∈ inwardLeafBatch0 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch0 (inwardTerminalNumer 11 72 4096 50 76 16 512 16 4) (inwardTerminalDen 16) inwardLeafBatch0_ok h
  exact @inwardBox_leaf 11 72 4096 50 76 16 16 4 1702167554017397877986295808 11141460353568422474092118016 200 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode36 : InwardBoxCertified 11141460353568422474092118016 22282920707136844948184236032 200 304 := by
  have h : (inwardTerminalNumer 9 18 512 50 76 16 512 16 4, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 18 512 50 76 16 512 16 4) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 18 512 50 76 16 16 4 11141460353568422474092118016 22282920707136844948184236032 200 304
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode34 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 200 304 :=
  inwardBox_splitP inwardNode35 inwardNode36

theorem inwardNode30 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 124 304 :=
  inwardBox_splitT inwardNode31 inwardNode34

theorem inwardNode26 : InwardBoxCertified 1702167554017397877986295808 22282920707136844948184236032 56 304 :=
  inwardBox_splitT inwardNode27 inwardNode30

theorem inwardNode42 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 56 76 := by
  have h : (inwardTerminalNumer 9 32 256 28 38 32 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 32 256 28 38 32 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 32 256 28 38 32 16 16 22282920707136844948184236032 79228162514264337593543950336 56 76
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode43 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 76 88 := by
  have h : (inwardTerminalNumer 9 32 256 19 22 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 32 256 19 22 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 32 256 19 22 16 16 16 22282920707136844948184236032 79228162514264337593543950336 76 88
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode41 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 56 88 :=
  inwardBox_splitT inwardNode42 inwardNode43

theorem inwardNode44 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 88 104 := by
  have h : (inwardTerminalNumer 9 32 256 22 26 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 32 256 22 26 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 32 256 22 26 16 64 16 22282920707136844948184236032 79228162514264337593543950336 88 104
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode40 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 56 104 :=
  inwardBox_splitT inwardNode41 inwardNode44

theorem inwardNode47 : InwardBoxCertified 22282920707136844948184236032 59421121885698253195157962752 104 136 := by
  have h : (inwardTerminalNumer 9 24 256 26 34 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 24 256 26 34 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 24 256 26 34 16 64 16 22282920707136844948184236032 59421121885698253195157962752 104 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode48 : InwardBoxCertified 59421121885698253195157962752 79228162514264337593543950336 104 136 := by
  have h : (inwardTerminalNumer 12 16 128 26 34 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 12 16 128 26 34 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 12 16 128 26 34 16 16 16 59421121885698253195157962752 79228162514264337593543950336 104 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode46 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 104 136 :=
  inwardBox_splitP inwardNode47 inwardNode48

theorem inwardNode51 : InwardBoxCertified 22282920707136844948184236032 59421121885698253195157962752 136 168 := by
  have h : (inwardTerminalNumer 9 24 256 34 42 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 24 256 34 42 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 24 256 34 42 16 32 16 22282920707136844948184236032 59421121885698253195157962752 136 168
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode52 : InwardBoxCertified 59421121885698253195157962752 79228162514264337593543950336 136 168 := by
  have h : (inwardTerminalNumer 12 16 128 34 42 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 12 16 128 34 42 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 12 16 128 34 42 16 16 16 59421121885698253195157962752 79228162514264337593543950336 136 168
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode50 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 136 168 :=
  inwardBox_splitP inwardNode51 inwardNode52

theorem inwardNode54 : InwardBoxCertified 22282920707136844948184236032 59421121885698253195157962752 168 200 := by
  have h : (inwardTerminalNumer 9 24 256 42 50 16 512 16 8, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 9 24 256 42 50 16 512 16 8) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 9 24 256 42 50 16 16 8 22282920707136844948184236032 59421121885698253195157962752 168 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode55 : InwardBoxCertified 59421121885698253195157962752 79228162514264337593543950336 168 200 := by
  have h : (inwardTerminalNumer 12 16 128 42 50 16 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 12 16 128 42 50 16 512 8 8) (inwardTerminalDen 8) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 12 16 128 42 50 16 8 8 59421121885698253195157962752 79228162514264337593543950336 168 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode53 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 168 200 :=
  inwardBox_splitP inwardNode54 inwardNode55

theorem inwardNode49 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 136 200 :=
  inwardBox_splitT inwardNode50 inwardNode53

theorem inwardNode45 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 104 200 :=
  inwardBox_splitT inwardNode46 inwardNode49

theorem inwardNode39 : InwardBoxCertified 22282920707136844948184236032 79228162514264337593543950336 56 200 :=
  inwardBox_splitT inwardNode40 inwardNode45

theorem inwardNode57 : InwardBoxCertified 79228162514264337593543950336 316912650057057350374175801344 56 76 := by
  have h : (inwardTerminalNumer 8 32 64 28 38 32 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 32 64 28 38 32 512 8 8) (inwardTerminalDen 8) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 32 64 28 38 32 8 8 79228162514264337593543950336 316912650057057350374175801344 56 76
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode61 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 76 96 := by
  have h : (inwardTerminalNumer 8 12 64 19 24 16 512 8 16, inwardTerminalDen 8) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 12 64 19 24 16 512 8 16) (inwardTerminalDen 8) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 12 64 19 24 16 8 16 79228162514264337593543950336 118842243771396506390315925504 76 96
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode62 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 96 120 := by
  have h : (inwardTerminalNumer 8 12 64 24 30 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 12 64 24 30 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 12 64 24 30 16 32 16 79228162514264337593543950336 118842243771396506390315925504 96 120
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode60 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 76 120 :=
  inwardBox_splitT inwardNode61 inwardNode62

theorem inwardNode64 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 120 152 := by
  have h : (inwardTerminalNumer 8 12 64 30 38 16 512 128 16, inwardTerminalDen 128) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 12 64 30 38 16 512 128 16) (inwardTerminalDen 128) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 12 64 30 38 16 128 16 79228162514264337593543950336 118842243771396506390315925504 120 152
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode66 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 152 176 := by
  have h : (inwardTerminalNumer 8 12 64 38 44 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 12 64 38 44 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 12 64 38 44 16 16 16 79228162514264337593543950336 118842243771396506390315925504 152 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode67 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 176 200 := by
  have h : (inwardTerminalNumer 8 12 64 44 50 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch1 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch1 (inwardTerminalNumer 8 12 64 44 50 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch1_ok h
  exact @inwardBox_leaf 8 12 64 44 50 16 16 16 79228162514264337593543950336 118842243771396506390315925504 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode65 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 152 200 :=
  inwardBox_splitT inwardNode66 inwardNode67

theorem inwardNode63 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 120 200 :=
  inwardBox_splitT inwardNode64 inwardNode65

theorem inwardNode59 : InwardBoxCertified 79228162514264337593543950336 118842243771396506390315925504 76 200 :=
  inwardBox_splitT inwardNode60 inwardNode63

theorem inwardNode69 : InwardBoxCertified 118842243771396506390315925504 316912650057057350374175801344 76 96 := by
  have h : (inwardTerminalNumer 12 32 64 19 24 16 512 8 8, inwardTerminalDen 8) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 32 64 19 24 16 512 8 8) (inwardTerminalDen 8) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 32 64 19 24 16 8 8 118842243771396506390315925504 316912650057057350374175801344 76 96
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode75 : InwardBoxCertified 118842243771396506390315925504 148552804714245632987894906880 96 120 := by
  have h : (inwardTerminalNumer 12 15 64 24 30 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 15 64 24 30 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 15 64 24 30 16 16 16 118842243771396506390315925504 148552804714245632987894906880 96 120
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode76 : InwardBoxCertified 118842243771396506390315925504 148552804714245632987894906880 120 136 := by
  have h : (inwardTerminalNumer 12 15 64 30 34 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 15 64 30 34 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 15 64 30 34 16 16 16 118842243771396506390315925504 148552804714245632987894906880 120 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode74 : InwardBoxCertified 118842243771396506390315925504 148552804714245632987894906880 96 136 :=
  inwardBox_splitT inwardNode75 inwardNode76

theorem inwardNode78 : InwardBoxCertified 148552804714245632987894906880 198070406285660843983859875840 96 120 := by
  have h : (inwardTerminalNumer 15 20 64 24 30 16 512 8 16, inwardTerminalDen 8) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 15 20 64 24 30 16 512 8 16) (inwardTerminalDen 8) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 15 20 64 24 30 16 8 16 148552804714245632987894906880 198070406285660843983859875840 96 120
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode79 : InwardBoxCertified 148552804714245632987894906880 198070406285660843983859875840 120 136 := by
  have h : (inwardTerminalNumer 15 20 64 30 34 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 15 20 64 30 34 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 15 20 64 30 34 16 16 16 148552804714245632987894906880 198070406285660843983859875840 120 136
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode77 : InwardBoxCertified 148552804714245632987894906880 198070406285660843983859875840 96 136 :=
  inwardBox_splitT inwardNode78 inwardNode79

theorem inwardNode73 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 96 136 :=
  inwardBox_splitP inwardNode74 inwardNode77

theorem inwardNode81 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 136 160 := by
  have h : (inwardTerminalNumer 12 16 64 34 40 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 16 64 34 40 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 16 64 34 40 16 32 16 118842243771396506390315925504 158456325028528675187087900672 136 160
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode82 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 136 160 := by
  have h : (inwardTerminalNumer 8 10 32 34 40 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 8 10 32 34 40 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 8 10 32 34 40 16 32 16 158456325028528675187087900672 198070406285660843983859875840 136 160
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode80 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 136 160 :=
  inwardBox_splitP inwardNode81 inwardNode82

theorem inwardNode72 : InwardBoxCertified 118842243771396506390315925504 198070406285660843983859875840 96 160 :=
  inwardBox_splitT inwardNode73 inwardNode80

theorem inwardNode85 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 160 176 := by
  have h : (inwardTerminalNumer 12 16 64 40 44 16 512 16 16, inwardTerminalDen 16) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 16 64 40 44 16 512 16 16) (inwardTerminalDen 16) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 16 64 40 44 16 16 16 118842243771396506390315925504 158456325028528675187087900672 160 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode86 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 176 200 := by
  have h : (inwardTerminalNumer 12 16 64 44 50 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 12 16 64 44 50 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 12 16 64 44 50 16 32 16 118842243771396506390315925504 158456325028528675187087900672 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode84 : InwardBoxCertified 118842243771396506390315925504 158456325028528675187087900672 160 200 :=
  inwardBox_splitT inwardNode85 inwardNode86

theorem inwardNode88 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 160 176 := by
  have h : (inwardTerminalNumer 8 10 32 40 44 16 512 32 16, inwardTerminalDen 32) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 8 10 32 40 44 16 512 32 16) (inwardTerminalDen 32) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 8 10 32 40 44 16 32 16 158456325028528675187087900672 198070406285660843983859875840 160 176
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem inwardNode89 : InwardBoxCertified 158456325028528675187087900672 198070406285660843983859875840 176 200 := by
  have h : (inwardTerminalNumer 8 10 32 44 50 16 512 64 16, inwardTerminalDen 64) ∈ inwardLeafBatch2 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem inwardLeafBatch2 (inwardTerminalNumer 8 10 32 44 50 16 512 64 16) (inwardTerminalDen 64) inwardLeafBatch2_ok h
  exact @inwardBox_leaf 8 10 32 44 50 16 64 16 158456325028528675187087900672 198070406285660843983859875840 176 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
