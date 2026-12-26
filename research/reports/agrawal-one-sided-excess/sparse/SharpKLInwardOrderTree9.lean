import SharpKLInwardOrderTree8

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode583 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1216 1472 := by
  have h : (inwardOrderTerminalNumer 12 14 32 304 368 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 12 14 32 304 368 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 12 14 32 304 368 16 64 4 237684487542793012780631851008 277298568799925181577403826176 1216 1472
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode584 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1472 1728 := by
  have h : (inwardOrderTerminalNumer 12 14 32 368 432 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 12 14 32 368 432 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 12 14 32 368 432 16 64 4 237684487542793012780631851008 277298568799925181577403826176 1472 1728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode582 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1216 1728 :=
  inwardOrderBox_splitT orderNode583 orderNode584

theorem orderNode586 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1216 1472 := by
  have h : (inwardOrderTerminalNumer 14 16 32 304 368 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 14 16 32 304 368 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 14 16 32 304 368 16 64 4 277298568799925181577403826176 316912650057057350374175801344 1216 1472
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode587 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1472 1728 := by
  have h : (inwardOrderTerminalNumer 14 16 32 368 432 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 14 16 32 368 432 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 14 16 32 368 432 16 64 4 277298568799925181577403826176 316912650057057350374175801344 1472 1728
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode585 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1216 1728 :=
  inwardOrderBox_splitT orderNode586 orderNode587

theorem orderNode581 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 1216 1728 :=
  inwardOrderBox_splitP orderNode582 orderNode585

theorem orderNode573 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 896 1728 :=
  inwardOrderBox_splitT orderNode574 orderNode581

theorem orderNode557 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 896 1728 :=
  inwardOrderBox_splitP orderNode558 orderNode573

theorem orderNode592 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1728 1984 := by
  have h : (inwardOrderTerminalNumer 8 10 32 432 496 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 8 10 32 432 496 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 8 10 32 432 496 16 32 2 158456325028528675187087900672 198070406285660843983859875840 1728 1984
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode593 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1984 2432 := by
  have h : (inwardOrderTerminalNumer 8 10 32 496 608 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 8 10 32 496 608 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 8 10 32 496 608 16 64 2 158456325028528675187087900672 198070406285660843983859875840 1984 2432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode591 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 1728 2432 :=
  inwardOrderBox_splitT orderNode592 orderNode593

theorem orderNode595 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1728 1984 := by
  have h : (inwardOrderTerminalNumer 10 12 32 432 496 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 10 12 32 432 496 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 10 12 32 432 496 16 32 2 198070406285660843983859875840 237684487542793012780631851008 1728 1984
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode596 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1984 2432 := by
  have h : (inwardOrderTerminalNumer 10 12 32 496 608 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 10 12 32 496 608 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 10 12 32 496 608 16 64 2 198070406285660843983859875840 237684487542793012780631851008 1984 2432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode594 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 1728 2432 :=
  inwardOrderBox_splitT orderNode595 orderNode596

theorem orderNode590 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 1728 2432 :=
  inwardOrderBox_splitP orderNode591 orderNode594

theorem orderNode599 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2432 2944 := by
  have h : (inwardOrderTerminalNumer 8 10 32 608 736 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 8 10 32 608 736 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 8 10 32 608 736 16 64 2 158456325028528675187087900672 198070406285660843983859875840 2432 2944
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode600 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2944 3456 := by
  have h : (inwardOrderTerminalNumer 8 10 32 736 864 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 8 10 32 736 864 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 8 10 32 736 864 16 64 2 158456325028528675187087900672 198070406285660843983859875840 2944 3456
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode598 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 2432 3456 :=
  inwardOrderBox_splitT orderNode599 orderNode600

theorem orderNode602 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 2432 2944 := by
  have h : (inwardOrderTerminalNumer 10 12 32 608 736 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 10 12 32 608 736 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 10 12 32 608 736 16 64 2 198070406285660843983859875840 237684487542793012780631851008 2432 2944
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode603 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 2944 3456 := by
  have h : (inwardOrderTerminalNumer 10 12 32 736 864 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 10 12 32 736 864 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 10 12 32 736 864 16 64 2 198070406285660843983859875840 237684487542793012780631851008 2944 3456
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode601 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 2432 3456 :=
  inwardOrderBox_splitT orderNode602 orderNode603

theorem orderNode597 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 2432 3456 :=
  inwardOrderBox_splitP orderNode598 orderNode601

theorem orderNode589 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 1728 3456 :=
  inwardOrderBox_splitT orderNode590 orderNode597

theorem orderNode607 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1728 1984 := by
  have h : (inwardOrderTerminalNumer 12 14 32 432 496 16 1024 32 4, inwardTerminalDen 32) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 12 14 32 432 496 16 1024 32 4) (inwardTerminalDen 32) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 12 14 32 432 496 16 32 4 237684487542793012780631851008 277298568799925181577403826176 1728 1984
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode608 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1984 2432 := by
  have h : (inwardOrderTerminalNumer 12 14 32 496 608 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch18 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch18 (inwardOrderTerminalNumer 12 14 32 496 608 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch18_ok h
  exact @inwardOrderBox_leaf 12 14 32 496 608 16 64 2 237684487542793012780631851008 277298568799925181577403826176 1984 2432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode606 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 1728 2432 :=
  inwardOrderBox_splitT orderNode607 orderNode608

theorem orderNode610 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1728 1984 := by
  have h : (inwardOrderTerminalNumer 14 16 32 432 496 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 14 16 32 432 496 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 14 16 32 432 496 16 64 4 277298568799925181577403826176 316912650057057350374175801344 1728 1984
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode611 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1984 2432 := by
  have h : (inwardOrderTerminalNumer 14 16 32 496 608 16 1024 128 4, inwardTerminalDen 128) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 14 16 32 496 608 16 1024 128 4) (inwardTerminalDen 128) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 14 16 32 496 608 16 128 4 277298568799925181577403826176 316912650057057350374175801344 1984 2432
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode609 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 1728 2432 :=
  inwardOrderBox_splitT orderNode610 orderNode611

theorem orderNode605 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 1728 2432 :=
  inwardOrderBox_splitP orderNode606 orderNode609

theorem orderNode614 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 2432 2944 := by
  have h : (inwardOrderTerminalNumer 12 14 32 608 736 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 12 14 32 608 736 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 12 14 32 608 736 16 64 2 237684487542793012780631851008 277298568799925181577403826176 2432 2944
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode615 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 2944 3456 := by
  have h : (inwardOrderTerminalNumer 12 14 32 736 864 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 12 14 32 736 864 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 12 14 32 736 864 16 64 2 237684487542793012780631851008 277298568799925181577403826176 2944 3456
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode613 : InwardOrderBoxCertified 237684487542793012780631851008 277298568799925181577403826176 2432 3456 :=
  inwardOrderBox_splitT orderNode614 orderNode615

theorem orderNode617 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 2432 2944 := by
  have h : (inwardOrderTerminalNumer 14 16 32 608 736 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 14 16 32 608 736 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 14 16 32 608 736 16 64 4 277298568799925181577403826176 316912650057057350374175801344 2432 2944
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode618 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 2944 3456 := by
  have h : (inwardOrderTerminalNumer 14 16 32 736 864 16 1024 64 4, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 14 16 32 736 864 16 1024 64 4) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 14 16 32 736 864 16 64 4 277298568799925181577403826176 316912650057057350374175801344 2944 3456
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode616 : InwardOrderBoxCertified 277298568799925181577403826176 316912650057057350374175801344 2432 3456 :=
  inwardOrderBox_splitT orderNode617 orderNode618

theorem orderNode612 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 2432 3456 :=
  inwardOrderBox_splitP orderNode613 orderNode616

theorem orderNode604 : InwardOrderBoxCertified 237684487542793012780631851008 316912650057057350374175801344 1728 3456 :=
  inwardOrderBox_splitT orderNode605 orderNode612

theorem orderNode588 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 1728 3456 :=
  inwardOrderBox_splitP orderNode589 orderNode604

theorem orderNode556 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 896 3456 :=
  inwardOrderBox_splitT orderNode557 orderNode588

theorem orderNode374 : InwardOrderBoxCertified 158456325028528675187087900672 316912650057057350374175801344 16 3456 :=
  inwardOrderBox_splitT orderNode375 orderNode556

theorem orderNode624 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 3456 4096 := by
  have h : (inwardOrderTerminalNumer 8 10 32 864 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 8 10 32 864 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 8 10 32 864 1024 16 64 2 158456325028528675187087900672 198070406285660843983859875840 3456 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode626 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 4096 5376 := by
  have h : (inwardOrderTerminalNumer 8 9 32 1024 1344 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 8 9 32 1024 1344 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 8 9 32 1024 1344 16 64 2 158456325028528675187087900672 178263365657094759585473888256 4096 5376
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode627 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 4096 5376 := by
  have h : (inwardOrderTerminalNumer 9 10 32 1024 1344 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 9 10 32 1024 1344 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 9 10 32 1024 1344 16 64 2 178263365657094759585473888256 198070406285660843983859875840 4096 5376
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode625 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 4096 5376 :=
  inwardOrderBox_splitP orderNode626 orderNode627

theorem orderNode623 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 3456 5376 :=
  inwardOrderBox_splitT orderNode624 orderNode625

theorem orderNode629 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 3456 4096 := by
  have h : (inwardOrderTerminalNumer 10 12 32 864 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 10 12 32 864 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 10 12 32 864 1024 16 64 2 198070406285660843983859875840 237684487542793012780631851008 3456 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode631 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 4096 4608 := by
  have h : (inwardOrderTerminalNumer 10 12 32 1024 1152 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 10 12 32 1024 1152 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 10 12 32 1024 1152 16 64 2 198070406285660843983859875840 237684487542793012780631851008 4096 4608
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode632 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 4608 5376 := by
  have h : (inwardOrderTerminalNumer 10 12 32 1152 1344 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 10 12 32 1152 1344 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 10 12 32 1152 1344 16 64 2 198070406285660843983859875840 237684487542793012780631851008 4608 5376
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode630 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 4096 5376 :=
  inwardOrderBox_splitT orderNode631 orderNode632

theorem orderNode628 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 3456 5376 :=
  inwardOrderBox_splitT orderNode629 orderNode630

theorem orderNode622 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 3456 5376 :=
  inwardOrderBox_splitP orderNode623 orderNode628

theorem orderNode636 : InwardOrderBoxCertified 158456325028528675187087900672 178263365657094759585473888256 5376 6656 := by
  have h : (inwardOrderTerminalNumer 8 9 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 8 9 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 8 9 32 1344 1664 16 64 2 158456325028528675187087900672 178263365657094759585473888256 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode637 : InwardOrderBoxCertified 178263365657094759585473888256 198070406285660843983859875840 5376 6656 := by
  have h : (inwardOrderTerminalNumer 9 10 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 9 10 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 9 10 32 1344 1664 16 64 2 178263365657094759585473888256 198070406285660843983859875840 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode635 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 5376 6656 :=
  inwardOrderBox_splitP orderNode636 orderNode637

theorem orderNode638 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 6656 7936 := by
  have h : (inwardOrderTerminalNumer 8 10 32 1664 1984 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 8 10 32 1664 1984 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 8 10 32 1664 1984 16 128 2 158456325028528675187087900672 198070406285660843983859875840 6656 7936
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode634 : InwardOrderBoxCertified 158456325028528675187087900672 198070406285660843983859875840 5376 7936 :=
  inwardOrderBox_splitT orderNode635 orderNode638

theorem orderNode641 : InwardOrderBoxCertified 198070406285660843983859875840 217877446914226928382245863424 5376 6656 := by
  have h : (inwardOrderTerminalNumer 10 11 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch19 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch19 (inwardOrderTerminalNumer 10 11 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch19_ok h
  exact @inwardOrderBox_leaf 10 11 32 1344 1664 16 64 2 198070406285660843983859875840 217877446914226928382245863424 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode642 : InwardOrderBoxCertified 217877446914226928382245863424 237684487542793012780631851008 5376 6656 := by
  have h : (inwardOrderTerminalNumer 11 12 32 1344 1664 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 11 12 32 1344 1664 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 11 12 32 1344 1664 16 64 2 217877446914226928382245863424 237684487542793012780631851008 5376 6656
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode640 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 5376 6656 :=
  inwardOrderBox_splitP orderNode641 orderNode642

theorem orderNode643 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 6656 7936 := by
  have h : (inwardOrderTerminalNumer 10 12 32 1664 1984 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch20 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch20 (inwardOrderTerminalNumer 10 12 32 1664 1984 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch20_ok h
  exact @inwardOrderBox_leaf 10 12 32 1664 1984 16 128 2 198070406285660843983859875840 237684487542793012780631851008 6656 7936
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode639 : InwardOrderBoxCertified 198070406285660843983859875840 237684487542793012780631851008 5376 7936 :=
  inwardOrderBox_splitT orderNode640 orderNode643

theorem orderNode633 : InwardOrderBoxCertified 158456325028528675187087900672 237684487542793012780631851008 5376 7936 :=
  inwardOrderBox_splitP orderNode634 orderNode639

end SharpKL
