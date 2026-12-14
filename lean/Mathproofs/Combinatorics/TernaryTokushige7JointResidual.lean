import Mathproofs.Combinatorics.TernaryTokushige7JointResidualData
import Mathproofs.Combinatorics.TernaryTokushige7Residual

/-!
# The 2,444 residual profiles: exact joint-colour certificates

`residualJT` stores `[NP, LB, G, PH, tag, idx]` under each residual profile key. A tag-zero code
uses an original one-colour certificate; a tag-one code uses a joint-colour certificate. Kernel
checks cover every residual profile, identify its packed profile `NP`, and validate every code.
The 32 numerical joint-certificate checks form `JointShapeCertificates7`. The generated
certificate modules prove all 32 checks, making `Statement 7` and `b(H(22,3)) = 16` unconditional.
-/

namespace Tokushige7

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry Tokushige7Walk TokushigeBlockCheck TokushigeJoint TokushigeJointCheck

/-- Fields of a residual certificate code. -/
def codeNP (code : List Nat) : Nat := code.getD 0 0
def codeLB (code : List Nat) : Nat := code.getD 1 0
def codeG (code : List Nat) : Nat := code.getD 2 0
def codePH (code : List Nat) : Nat := code.getD 3 0
def codeTag (code : List Nat) : Nat := code.getD 4 0
def codeIdx (code : List Nat) : Nat := code.getD 5 0

/-- The block sizes encoded by a residual code. -/
def codeSizes (code : List Nat) : List Nat :=
  [szL (codeNP code) (codeLB code) (codeG code) 0,
   szL (codeNP code) (codeLB code) (codeG code) 1,
   szL (codeNP code) (codeLB code) (codeG code) 2,
   szL (codeNP code) (codeLB code) (codeG code) 3,
   szL (codeNP code) (codeLB code) (codeG code) 4,
   szL (codeNP code) (codeLB code) (codeG code) 5,
   szL (codeNP code) (codeLB code) (codeG code) 6,
   szL (codeNP code) (codeLB code) (codeG code) 7,
   szL (codeNP code) (codeLB code) (codeG code) 8]

/-- The shape check selected by the certificate tag. -/
noncomputable def codeShapeOK (code : List Nat) : Bool :=
  if codeTag code = 0 then shapeOK shapeT (codeSizes code) (codeIdx code)
  else if codeTag code = 1 then shapeOK jointShapeT (codeSizes code) (codeIdx code)
  else false

/-- Validity of one residual certificate code. -/
noncomputable def residualValid (code : List Nat) : Bool :=
  decide (code.length = 6) && vOK (codeLB code) (codeG code) &&
    bands 7 (codeNP code) (codeLB code) (codeG code) (codePH code) && codeShapeOK code

theorem shapeOK_mem {T : ST} {l : List Nat} {idx : Nat} (h : shapeOK T l idx = true) :
    sortNZ l ∈ T.vals := by
  rcases ST.has_sound h with h0 | h0
  · have hz : (0 : Nat) ∈ sortNZ l := by rw [h0]; exact List.mem_cons_self
    exact (mem_sortNZ l 0 hz) rfl
  · exact h0

theorem jointShapeT_vals : jointShapeT.vals = jointCerts.map JointCert.shape := by
  decide +kernel

/-- A valid residual code proves the statement for every centre sequence of its profile. -/
theorem statement7_of_residualValid (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22)
    (hcerts : JointShapeCertificates7) (code : List Nat) (hvalid : residualValid code = true)
    (hn : nOf (codeNP code) = profile (u 0) (u 1) (u 2)) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  simp only [residualValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have hV := hvalid.1.1.2
  have hB := hvalid.1.2
  have hS := hvalid.2
  by_cases ht : codeTag code = 0
  · have hc : coal shapeT (codeNP code) (codeLB code) (codeG code) (codePH code)
        (codeIdx code) = true := by
      apply (and3_eq _ _ _).mpr
      exact ⟨hV, by simpa [codeShapeOK, ht] using hS, hB⟩
    exact statement7_certified u hu (hn ▸ coal_sound shapeT_vals hc)
  · by_cases ht1 : codeTag code = 1
    · have hmem : sortNZ (codeSizes code) ∈ jointShapeT.vals :=
        shapeOK_mem (by simpa [codeShapeOK, ht, ht1] using hS)
      rw [jointShapeT_vals] at hmem
      obtain ⟨c, hc, hcs⟩ := List.mem_map.mp hmem
      have hshape : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) (βOf (codeLB code))) =
          c.shape := by
        rw [← hn, shapeOf_eq, map_finRange9]
        simp only [blockSize_eq (codeNP code) hV]
        exact hcs.symm
      have hband := bands_sound hV hB
      rw [hn] at hband
      exact statement7_of_joint_cert (hcerts c hc)
        (fun s hs => jointBankFacts s (jointCert_sizes c hc s hs).2)
        (fun s hs hsmax => bankFacts_all s hs hsmax) jointBank0_eq u hu
        (βOf (codeLB code)) (φOf (codePH code)) hshape hband
    · simp [codeShapeOK, ht, ht1] at hS

/-- Key membership in a search tree, distinguished from the default value `[0]`. -/
noncomputable def ST.hasKey (t : ST) (i : Nat) : Bool := !(eqL (t.find i) [0])

theorem ST.hasKey_sound {t : ST} {i : Nat} (h : t.hasKey i = true) : t.find i ∈ t.vals := by
  apply (t.find_mem i).resolve_left
  intro he
  simp [ST.hasKey, he, eqL] at h

/-- The packed key and packed profile of a nine-entry list. -/
def profileKey (p : List Nat) : Nat :=
  key9 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) (p.getD 4 0)
    (p.getD 5 0) (p.getD 6 0) (p.getD 7 0) (p.getD 8 0)
def profilePack (p : List Nat) : Nat :=
  pack9 (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) (p.getD 3 0) (p.getD 4 0)
    (p.getD 5 0) (p.getD 6 0) (p.getD 7 0) (p.getD 8 0)

/-- Lookup coverage and agreement of the stored `NP` with the profile. -/
noncomputable def residualLookupOK (p : List Nat) : Bool :=
  residualJT.hasKey (profileKey p) &&
    decide ((residualJT.find (profileKey p)).getD 0 0 = profilePack p)

theorem residualLookup : ∀ p ∈ residual7, residualLookupOK p = true := by
  have h : residual7.all residualLookupOK = true := by decide +kernel
  intro p hp
  exact List.all_eq_true.mp h p hp

theorem residualValid_all : residualJT.vals.all residualValid = true := by
  decide +kernel

/-- **All 2,444 residual profiles follow from the 32 numerical certificate checks.** -/
theorem statement7_residual_of_jointCertificates (hcerts : JointShapeCertificates7) : Residual7 := by
  intro u hu hp
  let p := (List.finRange 9).map (profile (u 0) (u 1) (u 2))
  have hl := residualLookup p hp
  simp only [residualLookupOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  have hmem : residualJT.find (profileKey p) ∈ residualJT.vals := ST.hasKey_sound hl.1
  have hvalid : residualValid (residualJT.find (profileKey p)) = true :=
    List.all_eq_true.mp residualValid_all _ hmem
  apply statement7_of_residualValid u hu hcerts _ hvalid
  have hNP : (residualJT.find (profileKey p)).getD 0 0 = profilePack p := hl.2
  have htot := sum9_profile u hu
  simp only [sum9] at htot
  have hlt : ∀ t, profile (u 0) (u 1) (u 2) t < 32 := by
    intro t
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩ <;> omega
  simp only [codeNP]
  rw [hNP]
  have hpack := nOf_pack9 (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4) (hlt 5) (hlt 6) (hlt 7) (hlt 8)
  have heta := vec9_eta (profile (u 0) (u 1) (u 2))
  simp only [p, profilePack, map_finRange9] at hpack ⊢
  exact hpack.trans heta

/-- **Tokushige's Statement 7 from the 32 remaining numerical checks.** -/
theorem statement7_of_jointCertificates : JointShapeCertificates7 → Statement 7 :=
  fun hcerts => statement7_iff_residual.mpr (statement7_residual_of_jointCertificates hcerts)

/-- The burning number of `H(22,3)` follows from the 32 numerical checks. -/
theorem burningNumber_22_of_jointCertificates : JointShapeCertificates7 → BurningNumberIs 22 16 :=
  fun hcerts => burningNumber_22_of_statement7 (statement7_of_jointCertificates hcerts)

/-- **All 2,444 residual profiles are proved.** -/
theorem statement7_residual : Residual7 :=
  statement7_residual_of_jointCertificates jointShapeCertificates7

/-- **Tokushige's Statement 7, unconditionally.** -/
theorem statement7 : Statement 7 := statement7_iff_residual.mpr statement7_residual

/-- The burning number of `H(22,3)` is `16`, unconditionally. -/
theorem burningNumber_22 : BurningNumberIs 22 16 :=
  burningNumber_22_of_statement7 statement7

end Tokushige7

#print axioms Tokushige7.statement7_residual_of_jointCertificates
#print axioms Tokushige7.statement7_of_jointCertificates
#print axioms Tokushige7.burningNumber_22_of_jointCertificates
#print axioms Tokushige7.statement7_residual
#print axioms Tokushige7.statement7
#print axioms Tokushige7.burningNumber_22
