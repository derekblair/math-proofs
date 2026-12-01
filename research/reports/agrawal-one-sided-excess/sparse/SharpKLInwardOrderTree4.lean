import SharpKLInwardOrderTree3

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orderNode258 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 3072 4096 :=
  inwardOrderBox_splitP orderNode259 orderNode260

theorem orderNode252 : InwardOrderBoxCertified 14167099448608935641088 125728285239921434169442304 2048 4096 :=
  inwardOrderBox_splitT orderNode253 orderNode258

theorem orderNode267 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 2048 2560 := by
  have h : (inwardOrderTerminalNumer 13 72 65536 512 640 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 13 72 65536 512 640 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 13 72 65536 512 640 16 128 2 125728285239921434169442304 696341272098026404630757376 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode268 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 2048 2560 := by
  have h : (inwardOrderTerminalNumer 9 16 8192 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 9 16 8192 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 9 16 8192 512 640 16 64 2 696341272098026404630757376 1237940039285380274899124224 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode266 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 2048 2560 :=
  inwardOrderBox_splitP orderNode267 orderNode268

theorem orderNode271 : InwardOrderBoxCertified 125728285239921434169442304 290142196707511001929482240 2560 3072 := by
  have h : (inwardOrderTerminalNumer 13 30 65536 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 13 30 65536 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 13 30 65536 640 768 16 64 2 125728285239921434169442304 290142196707511001929482240 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode272 : InwardOrderBoxCertified 290142196707511001929482240 696341272098026404630757376 2560 3072 := by
  have h : (inwardOrderTerminalNumer 15 36 32768 640 768 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 15 36 32768 640 768 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 15 36 32768 640 768 16 128 2 290142196707511001929482240 696341272098026404630757376 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode270 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 2560 3072 :=
  inwardOrderBox_splitP orderNode271 orderNode272

theorem orderNode273 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 2560 3072 := by
  have h : (inwardOrderTerminalNumer 9 16 8192 640 768 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 9 16 8192 640 768 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 9 16 8192 640 768 16 128 2 696341272098026404630757376 1237940039285380274899124224 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode269 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 2560 3072 :=
  inwardOrderBox_splitP orderNode270 orderNode273

theorem orderNode265 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 2048 3072 :=
  inwardOrderBox_splitT orderNode266 orderNode269

theorem orderNode275 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 2048 2560 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 8 18 4096 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 8 18 4096 512 640 16 64 2 1237940039285380274899124224 2785365088392105618523029504 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode276 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 2560 3072 := by
  have h : (inwardOrderTerminalNumer 8 18 4096 640 768 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 8 18 4096 640 768 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 8 18 4096 640 768 16 128 2 1237940039285380274899124224 2785365088392105618523029504 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode274 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 2048 3072 :=
  inwardOrderBox_splitT orderNode275 orderNode276

theorem orderNode264 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 2048 3072 :=
  inwardOrderBox_splitP orderNode265 orderNode274

theorem orderNode281 : InwardOrderBoxCertified 125728285239921434169442304 290142196707511001929482240 3072 3584 := by
  have h : (inwardOrderTerminalNumer 13 30 65536 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 13 30 65536 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 13 30 65536 768 896 16 64 2 125728285239921434169442304 290142196707511001929482240 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode283 : InwardOrderBoxCertified 290142196707511001929482240 464227514732017603087171584 3072 3584 := by
  have h : (inwardOrderTerminalNumer 15 24 32768 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 15 24 32768 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 15 24 32768 768 896 16 64 2 290142196707511001929482240 464227514732017603087171584 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode284 : InwardOrderBoxCertified 464227514732017603087171584 696341272098026404630757376 3072 3584 := by
  have h : (inwardOrderTerminalNumer 12 18 16384 768 896 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 12 18 16384 768 896 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 12 18 16384 768 896 16 128 2 464227514732017603087171584 696341272098026404630757376 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode282 : InwardOrderBoxCertified 290142196707511001929482240 696341272098026404630757376 3072 3584 :=
  inwardOrderBox_splitP orderNode283 orderNode284

theorem orderNode280 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 3072 3584 :=
  inwardOrderBox_splitP orderNode281 orderNode282

theorem orderNode286 : InwardOrderBoxCertified 125728285239921434169442304 290142196707511001929482240 3584 4096 := by
  have h : (inwardOrderTerminalNumer 13 30 65536 896 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 13 30 65536 896 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 13 30 65536 896 1024 16 128 2 125728285239921434169442304 290142196707511001929482240 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode288 : InwardOrderBoxCertified 290142196707511001929482240 464227514732017603087171584 3584 4096 := by
  have h : (inwardOrderTerminalNumer 15 24 32768 896 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 15 24 32768 896 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 15 24 32768 896 1024 16 128 2 290142196707511001929482240 464227514732017603087171584 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode290 : InwardOrderBoxCertified 464227514732017603087171584 696341272098026404630757376 3584 3840 := by
  have h : (inwardOrderTerminalNumer 12 18 16384 896 960 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch8 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch8 (inwardOrderTerminalNumer 12 18 16384 896 960 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch8_ok h
  exact @inwardOrderBox_leaf 12 18 16384 896 960 16 64 2 464227514732017603087171584 696341272098026404630757376 3584 3840
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode291 : InwardOrderBoxCertified 464227514732017603087171584 696341272098026404630757376 3840 4096 := by
  have h : (inwardOrderTerminalNumer 12 18 16384 960 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 12 18 16384 960 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 12 18 16384 960 1024 16 128 2 464227514732017603087171584 696341272098026404630757376 3840 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode289 : InwardOrderBoxCertified 464227514732017603087171584 696341272098026404630757376 3584 4096 :=
  inwardOrderBox_splitT orderNode290 orderNode291

theorem orderNode287 : InwardOrderBoxCertified 290142196707511001929482240 696341272098026404630757376 3584 4096 :=
  inwardOrderBox_splitP orderNode288 orderNode289

theorem orderNode285 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 3584 4096 :=
  inwardOrderBox_splitP orderNode286 orderNode287

theorem orderNode279 : InwardOrderBoxCertified 125728285239921434169442304 696341272098026404630757376 3072 4096 :=
  inwardOrderBox_splitT orderNode280 orderNode285

theorem orderNode294 : InwardOrderBoxCertified 696341272098026404630757376 928455029464035206174343168 3072 3584 := by
  have h : (inwardOrderTerminalNumer 9 12 8192 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 12 8192 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 12 8192 768 896 16 64 2 696341272098026404630757376 928455029464035206174343168 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode295 : InwardOrderBoxCertified 928455029464035206174343168 1237940039285380274899124224 3072 3584 := by
  have h : (inwardOrderTerminalNumer 12 16 8192 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 12 16 8192 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 12 16 8192 768 896 16 64 2 928455029464035206174343168 1237940039285380274899124224 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode293 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 3072 3584 :=
  inwardOrderBox_splitP orderNode294 orderNode295

theorem orderNode297 : InwardOrderBoxCertified 696341272098026404630757376 928455029464035206174343168 3584 4096 := by
  have h : (inwardOrderTerminalNumer 9 12 8192 896 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 12 8192 896 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 12 8192 896 1024 16 128 2 696341272098026404630757376 928455029464035206174343168 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode298 : InwardOrderBoxCertified 928455029464035206174343168 1237940039285380274899124224 3584 4096 := by
  have h : (inwardOrderTerminalNumer 12 16 8192 896 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 12 16 8192 896 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 12 16 8192 896 1024 16 64 2 928455029464035206174343168 1237940039285380274899124224 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode296 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 3584 4096 :=
  inwardOrderBox_splitP orderNode297 orderNode298

theorem orderNode292 : InwardOrderBoxCertified 696341272098026404630757376 1237940039285380274899124224 3072 4096 :=
  inwardOrderBox_splitT orderNode293 orderNode296

theorem orderNode278 : InwardOrderBoxCertified 125728285239921434169442304 1237940039285380274899124224 3072 4096 :=
  inwardOrderBox_splitP orderNode279 orderNode292

theorem orderNode301 : InwardOrderBoxCertified 1237940039285380274899124224 1856910058928070412348686336 3072 3584 := by
  have h : (inwardOrderTerminalNumer 8 12 4096 768 896 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 8 12 4096 768 896 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 8 12 4096 768 896 16 64 2 1237940039285380274899124224 1856910058928070412348686336 3072 3584
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode302 : InwardOrderBoxCertified 1237940039285380274899124224 1856910058928070412348686336 3584 4096 := by
  have h : (inwardOrderTerminalNumer 8 12 4096 896 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 8 12 4096 896 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 8 12 4096 896 1024 16 64 2 1237940039285380274899124224 1856910058928070412348686336 3584 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode300 : InwardOrderBoxCertified 1237940039285380274899124224 1856910058928070412348686336 3072 4096 :=
  inwardOrderBox_splitT orderNode301 orderNode302

theorem orderNode303 : InwardOrderBoxCertified 1856910058928070412348686336 2785365088392105618523029504 3072 4096 := by
  have h : (inwardOrderTerminalNumer 12 18 4096 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨7, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 12 18 4096 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 12 18 4096 768 1024 16 128 2 1856910058928070412348686336 2785365088392105618523029504 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode299 : InwardOrderBoxCertified 1237940039285380274899124224 2785365088392105618523029504 3072 4096 :=
  inwardOrderBox_splitP orderNode300 orderNode303

theorem orderNode277 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 3072 4096 :=
  inwardOrderBox_splitP orderNode278 orderNode299

theorem orderNode263 : InwardOrderBoxCertified 125728285239921434169442304 2785365088392105618523029504 2048 4096 :=
  inwardOrderBox_splitT orderNode264 orderNode277

theorem orderNode251 : InwardOrderBoxCertified 14167099448608935641088 2785365088392105618523029504 2048 4096 :=
  inwardOrderBox_splitP orderNode252 orderNode263

theorem orderNode309 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 2048 2560 := by
  have h : (inwardOrderTerminalNumer 9 18 2048 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨8, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 18 2048 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 18 2048 512 640 16 64 2 2785365088392105618523029504 5570730176784211237046059008 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode310 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 2560 3072 := by
  have h : (inwardOrderTerminalNumer 9 18 2048 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 18 2048 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 18 2048 640 768 16 64 2 2785365088392105618523029504 5570730176784211237046059008 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode308 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 2048 3072 :=
  inwardOrderBox_splitT orderNode309 orderNode310

theorem orderNode312 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 2048 2560 := by
  have h : (inwardOrderTerminalNumer 9 20 1024 512 640 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 20 1024 512 640 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 20 1024 512 640 16 64 2 5570730176784211237046059008 12379400392853802748991242240 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode313 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 2560 3072 := by
  have h : (inwardOrderTerminalNumer 9 20 1024 640 768 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨11, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 20 1024 640 768 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 20 1024 640 768 16 128 2 5570730176784211237046059008 12379400392853802748991242240 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode311 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 2048 3072 :=
  inwardOrderBox_splitT orderNode312 orderNode313

theorem orderNode307 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 2048 3072 :=
  inwardOrderBox_splitP orderNode308 orderNode311

theorem orderNode316 : InwardOrderBoxCertified 2785365088392105618523029504 4023305127677485893422153728 3072 4096 := by
  have h : (inwardOrderTerminalNumer 9 13 2048 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 13 2048 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 13 2048 768 1024 16 64 2 2785365088392105618523029504 4023305127677485893422153728 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode317 : InwardOrderBoxCertified 4023305127677485893422153728 5570730176784211237046059008 3072 4096 := by
  have h : (inwardOrderTerminalNumer 13 18 2048 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨13, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 13 18 2048 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 13 18 2048 768 1024 16 64 2 4023305127677485893422153728 5570730176784211237046059008 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode315 : InwardOrderBoxCertified 2785365088392105618523029504 5570730176784211237046059008 3072 4096 :=
  inwardOrderBox_splitP orderNode316 orderNode317

theorem orderNode319 : InwardOrderBoxCertified 5570730176784211237046059008 8046610255354971786844307456 3072 4096 := by
  have h : (inwardOrderTerminalNumer 9 13 1024 768 1024 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 9 13 1024 768 1024 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 9 13 1024 768 1024 16 64 2 5570730176784211237046059008 8046610255354971786844307456 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode320 : InwardOrderBoxCertified 8046610255354971786844307456 12379400392853802748991242240 3072 4096 := by
  have h : (inwardOrderTerminalNumer 13 20 1024 768 1024 16 1024 128 2, inwardTerminalDen 128) ∈ orderLeafBatch9 :=
    List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch9 (inwardOrderTerminalNumer 13 20 1024 768 1024 16 1024 128 2) (inwardTerminalDen 128) orderLeafBatch9_ok h
  exact @inwardOrderBox_leaf 13 20 1024 768 1024 16 128 2 8046610255354971786844307456 12379400392853802748991242240 3072 4096
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode318 : InwardOrderBoxCertified 5570730176784211237046059008 12379400392853802748991242240 3072 4096 :=
  inwardOrderBox_splitP orderNode319 orderNode320

theorem orderNode314 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 3072 4096 :=
  inwardOrderBox_splitP orderNode315 orderNode318

theorem orderNode306 : InwardOrderBoxCertified 2785365088392105618523029504 12379400392853802748991242240 2048 4096 :=
  inwardOrderBox_splitT orderNode307 orderNode314

theorem orderNode325 : InwardOrderBoxCertified 12379400392853802748991242240 19807040628566084398385987584 2048 2560 := by
  have h : (inwardOrderTerminalNumer 10 16 512 512 640 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 10 16 512 512 640 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 10 16 512 512 640 16 32 2 12379400392853802748991242240 19807040628566084398385987584 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode326 : InwardOrderBoxCertified 19807040628566084398385987584 27234680864278366047780732928 2048 2560 := by
  have h : (inwardOrderTerminalNumer 8 11 256 512 640 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 8 11 256 512 640 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 8 11 256 512 640 16 32 2 19807040628566084398385987584 27234680864278366047780732928 2048 2560
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode324 : InwardOrderBoxCertified 12379400392853802748991242240 27234680864278366047780732928 2048 2560 :=
  inwardOrderBox_splitP orderNode325 orderNode326

theorem orderNode328 : InwardOrderBoxCertified 12379400392853802748991242240 19807040628566084398385987584 2560 3072 := by
  have h : (inwardOrderTerminalNumer 10 16 512 640 768 16 1024 64 2, inwardTerminalDen 64) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨2, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 10 16 512 640 768 16 1024 64 2) (inwardTerminalDen 64) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 10 16 512 640 768 16 64 2 12379400392853802748991242240 19807040628566084398385987584 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

theorem orderNode329 : InwardOrderBoxCertified 19807040628566084398385987584 27234680864278366047780732928 2560 3072 := by
  have h : (inwardOrderTerminalNumer 8 11 256 640 768 16 1024 32 2, inwardTerminalDen 32) ∈ orderLeafBatch10 :=
    List.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩
  have ok := @inward_numeric_of_mem orderLeafBatch10 (inwardOrderTerminalNumer 8 11 256 640 768 16 1024 32 2) (inwardTerminalDen 32) orderLeafBatch10_ok h
  exact @inwardOrderBox_leaf 8 11 256 640 768 16 32 2 19807040628566084398385987584 27234680864278366047780732928 2560 3072
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ok

end SharpKL
