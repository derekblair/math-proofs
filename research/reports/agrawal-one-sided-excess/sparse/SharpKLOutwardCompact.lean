import SharpKLOutwardLeaves4to19
import SharpKLOutwardLeaves20to35
import SharpKLOutwardLeaves36to51
import SharpKLOutwardLeaves52to67
import SharpKLOutwardLeaves68to83
import SharpKLOutwardLeaves84to99
import SharpKLOutwardLeaves100to115
import SharpKLOutwardLeaves116to130

namespace SharpKL
open Real Set

/-- A sharp bound on a closed outward parameter rectangle. Its normalized
tilt uses eighths and probability uses sixty-fourths. -/
def OutwardBoxCertified (P₀ P₁ T₀ T₁ : ℕ) : Prop :=
    ∀ {n : ℕ} {p a : ℝ}, 0<n → 0<p → p≤1/2 → 0≤a → 512≤(n:ℝ)*p →
      p∈Icc ((P₀:ℝ)/64) ((P₁:ℝ)/64) →
      a*((n:ℝ)*p)∈Icc ((T₀:ℝ)/8) ((T₁:ℝ)/8) →
      2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1

private theorem outwardBox_leaf {P₀ P₁ T₀ T₁ N K : ℕ}
    (hP₀ : P₀<64) (hP₁ : P₁<64) (hN : 0<N) (hK₀ : 0<K) (hK : K≤N)
    (hS : 64*N^2≤2^129) (ok : outwardIndexedOK P₀ P₁ T₀ T₁ N K) :
    OutwardBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn hp hp' ha hB hP hT
  exact outwardIndexedOK_sound hP₀ hP₁ hN hK₀ hK hS hn hp hp' ha hB hP hT ok

private theorem outwardBox_splitP {P₀ M P₁ T₀ T₁ : ℕ}
    (h₀ : OutwardBoxCertified P₀ M T₀ T₁) (h₁ : OutwardBoxCertified M P₁ T₀ T₁) :
    OutwardBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn hp hp' ha hB hP hT
  rcases le_total p ((M:ℝ)/64) with hl|hr
  · exact h₀ hn hp hp' ha hB ⟨hP.1,hl⟩ hT
  · exact h₁ hn hp hp' ha hB ⟨hr,hP.2⟩ hT

private theorem outwardBox_splitT {P₀ P₁ T₀ M T₁ : ℕ}
    (h₀ : OutwardBoxCertified P₀ P₁ T₀ M) (h₁ : OutwardBoxCertified P₀ P₁ M T₁) :
    OutwardBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn hp hp' ha hB hP hT
  rcases le_total (a*((n:ℝ)*p)) ((M:ℝ)/8) with hl|hr
  · exact h₀ hn hp hp' ha hB hP ⟨hT.1,hl⟩
  · exact h₁ hn hp hp' ha hB hP ⟨hr,hT.2⟩

private theorem outwardNode_8 : OutwardBoxCertified 0 16 12 15 :=
  outwardBox_leaf (N:=32) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardPilot1

private theorem outwardNode_10 : OutwardBoxCertified 16 24 12 15 :=
  outwardBox_leaf (N:=32) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardPilot2

private theorem outwardNode_12 : OutwardBoxCertified 24 32 12 13 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardPilot3

private theorem outwardNode_13 : OutwardBoxCertified 24 32 13 15 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardPilot4

private theorem outwardNode_11 : OutwardBoxCertified 24 32 12 15 :=
  outwardBox_splitT outwardNode_12 outwardNode_13

private theorem outwardNode_9 : OutwardBoxCertified 16 32 12 15 :=
  outwardBox_splitP outwardNode_10 outwardNode_11

private theorem outwardNode_7 : OutwardBoxCertified 0 32 12 15 :=
  outwardBox_splitP outwardNode_8 outwardNode_9

private theorem outwardNode_17 : OutwardBoxCertified 0 8 15 17 :=
  outwardBox_leaf (N:=32) (K:=20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_4

private theorem outwardNode_18 : OutwardBoxCertified 8 16 15 17 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_5

private theorem outwardNode_16 : OutwardBoxCertified 0 16 15 17 :=
  outwardBox_splitP outwardNode_17 outwardNode_18

private theorem outwardNode_21 : OutwardBoxCertified 0 8 17 18 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_6

private theorem outwardNode_22 : OutwardBoxCertified 0 8 18 19 :=
  outwardBox_leaf (N:=32) (K:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_7

private theorem outwardNode_20 : OutwardBoxCertified 0 8 17 19 :=
  outwardBox_splitT outwardNode_21 outwardNode_22

private theorem outwardNode_24 : OutwardBoxCertified 8 16 17 18 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_8

private theorem outwardNode_25 : OutwardBoxCertified 8 16 18 19 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_9

private theorem outwardNode_23 : OutwardBoxCertified 8 16 17 19 :=
  outwardBox_splitT outwardNode_24 outwardNode_25

private theorem outwardNode_19 : OutwardBoxCertified 0 16 17 19 :=
  outwardBox_splitP outwardNode_20 outwardNode_23

private theorem outwardNode_15 : OutwardBoxCertified 0 16 15 19 :=
  outwardBox_splitT outwardNode_16 outwardNode_19

private theorem outwardNode_28 : OutwardBoxCertified 16 24 15 17 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_10

private theorem outwardNode_30 : OutwardBoxCertified 24 32 15 16 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_11

private theorem outwardNode_31 : OutwardBoxCertified 24 32 16 17 :=
  outwardBox_leaf (N:=32) (K:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_12

private theorem outwardNode_29 : OutwardBoxCertified 24 32 15 17 :=
  outwardBox_splitT outwardNode_30 outwardNode_31

private theorem outwardNode_27 : OutwardBoxCertified 16 32 15 17 :=
  outwardBox_splitP outwardNode_28 outwardNode_29

private theorem outwardNode_34 : OutwardBoxCertified 16 24 17 18 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_13

private theorem outwardNode_35 : OutwardBoxCertified 16 24 18 19 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_14

private theorem outwardNode_33 : OutwardBoxCertified 16 24 17 19 :=
  outwardBox_splitT outwardNode_34 outwardNode_35

private theorem outwardNode_37 : OutwardBoxCertified 24 32 17 18 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_15

private theorem outwardNode_38 : OutwardBoxCertified 24 32 18 19 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_16

private theorem outwardNode_36 : OutwardBoxCertified 24 32 17 19 :=
  outwardBox_splitT outwardNode_37 outwardNode_38

private theorem outwardNode_32 : OutwardBoxCertified 16 32 17 19 :=
  outwardBox_splitP outwardNode_33 outwardNode_36

private theorem outwardNode_26 : OutwardBoxCertified 16 32 15 19 :=
  outwardBox_splitT outwardNode_27 outwardNode_32

private theorem outwardNode_14 : OutwardBoxCertified 0 32 15 19 :=
  outwardBox_splitP outwardNode_15 outwardNode_26

private theorem outwardNode_6 : OutwardBoxCertified 0 32 12 19 :=
  outwardBox_splitT outwardNode_7 outwardNode_14

private theorem outwardNode_43 : OutwardBoxCertified 0 8 19 20 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_17

private theorem outwardNode_45 : OutwardBoxCertified 0 8 20 21 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_18

private theorem outwardNode_46 : OutwardBoxCertified 0 8 21 22 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_19

private theorem outwardNode_44 : OutwardBoxCertified 0 8 20 22 :=
  outwardBox_splitT outwardNode_45 outwardNode_46

private theorem outwardNode_42 : OutwardBoxCertified 0 8 19 22 :=
  outwardBox_splitT outwardNode_43 outwardNode_44

private theorem outwardNode_48 : OutwardBoxCertified 8 16 19 20 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_20

private theorem outwardNode_50 : OutwardBoxCertified 8 16 20 21 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_21

private theorem outwardNode_51 : OutwardBoxCertified 8 16 21 22 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_22

private theorem outwardNode_49 : OutwardBoxCertified 8 16 20 22 :=
  outwardBox_splitT outwardNode_50 outwardNode_51

private theorem outwardNode_47 : OutwardBoxCertified 8 16 19 22 :=
  outwardBox_splitT outwardNode_48 outwardNode_49

private theorem outwardNode_41 : OutwardBoxCertified 0 16 19 22 :=
  outwardBox_splitP outwardNode_42 outwardNode_47

private theorem outwardNode_56 : OutwardBoxCertified 0 4 22 23 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_23

private theorem outwardNode_57 : OutwardBoxCertified 4 8 22 23 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_24

private theorem outwardNode_55 : OutwardBoxCertified 0 8 22 23 :=
  outwardBox_splitP outwardNode_56 outwardNode_57

private theorem outwardNode_59 : OutwardBoxCertified 0 4 23 24 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_25

private theorem outwardNode_60 : OutwardBoxCertified 4 8 23 24 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_26

private theorem outwardNode_58 : OutwardBoxCertified 0 8 23 24 :=
  outwardBox_splitP outwardNode_59 outwardNode_60

private theorem outwardNode_54 : OutwardBoxCertified 0 8 22 24 :=
  outwardBox_splitT outwardNode_55 outwardNode_58

private theorem outwardNode_62 : OutwardBoxCertified 8 16 22 23 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_27

private theorem outwardNode_63 : OutwardBoxCertified 8 16 23 24 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_28

private theorem outwardNode_61 : OutwardBoxCertified 8 16 22 24 :=
  outwardBox_splitT outwardNode_62 outwardNode_63

private theorem outwardNode_53 : OutwardBoxCertified 0 16 22 24 :=
  outwardBox_splitP outwardNode_54 outwardNode_61

private theorem outwardNode_67 : OutwardBoxCertified 0 4 24 25 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_29

private theorem outwardNode_68 : OutwardBoxCertified 4 8 24 25 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_30

private theorem outwardNode_66 : OutwardBoxCertified 0 8 24 25 :=
  outwardBox_splitP outwardNode_67 outwardNode_68

private theorem outwardNode_70 : OutwardBoxCertified 0 4 25 26 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_31

private theorem outwardNode_71 : OutwardBoxCertified 4 8 25 26 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_32

private theorem outwardNode_69 : OutwardBoxCertified 0 8 25 26 :=
  outwardBox_splitP outwardNode_70 outwardNode_71

private theorem outwardNode_65 : OutwardBoxCertified 0 8 24 26 :=
  outwardBox_splitT outwardNode_66 outwardNode_69

private theorem outwardNode_73 : OutwardBoxCertified 8 16 24 25 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_33

private theorem outwardNode_74 : OutwardBoxCertified 8 16 25 26 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_34

private theorem outwardNode_72 : OutwardBoxCertified 8 16 24 26 :=
  outwardBox_splitT outwardNode_73 outwardNode_74

private theorem outwardNode_64 : OutwardBoxCertified 0 16 24 26 :=
  outwardBox_splitP outwardNode_65 outwardNode_72

private theorem outwardNode_52 : OutwardBoxCertified 0 16 22 26 :=
  outwardBox_splitT outwardNode_53 outwardNode_64

private theorem outwardNode_40 : OutwardBoxCertified 0 16 19 26 :=
  outwardBox_splitT outwardNode_41 outwardNode_52

private theorem outwardNode_78 : OutwardBoxCertified 16 24 19 20 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_35

private theorem outwardNode_80 : OutwardBoxCertified 16 24 20 21 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_36

private theorem outwardNode_81 : OutwardBoxCertified 16 24 21 22 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_37

private theorem outwardNode_79 : OutwardBoxCertified 16 24 20 22 :=
  outwardBox_splitT outwardNode_80 outwardNode_81

private theorem outwardNode_77 : OutwardBoxCertified 16 24 19 22 :=
  outwardBox_splitT outwardNode_78 outwardNode_79

private theorem outwardNode_83 : OutwardBoxCertified 24 32 19 20 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_38

private theorem outwardNode_85 : OutwardBoxCertified 24 32 20 21 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_39

private theorem outwardNode_86 : OutwardBoxCertified 24 32 21 22 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_40

private theorem outwardNode_84 : OutwardBoxCertified 24 32 20 22 :=
  outwardBox_splitT outwardNode_85 outwardNode_86

private theorem outwardNode_82 : OutwardBoxCertified 24 32 19 22 :=
  outwardBox_splitT outwardNode_83 outwardNode_84

private theorem outwardNode_76 : OutwardBoxCertified 16 32 19 22 :=
  outwardBox_splitP outwardNode_77 outwardNode_82

private theorem outwardNode_90 : OutwardBoxCertified 16 24 22 23 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_41

private theorem outwardNode_91 : OutwardBoxCertified 16 24 23 24 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_42

private theorem outwardNode_89 : OutwardBoxCertified 16 24 22 24 :=
  outwardBox_splitT outwardNode_90 outwardNode_91

private theorem outwardNode_93 : OutwardBoxCertified 16 24 24 25 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_43

private theorem outwardNode_94 : OutwardBoxCertified 16 24 25 26 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_44

private theorem outwardNode_92 : OutwardBoxCertified 16 24 24 26 :=
  outwardBox_splitT outwardNode_93 outwardNode_94

private theorem outwardNode_88 : OutwardBoxCertified 16 24 22 26 :=
  outwardBox_splitT outwardNode_89 outwardNode_92

private theorem outwardNode_97 : OutwardBoxCertified 24 28 22 24 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_45

private theorem outwardNode_98 : OutwardBoxCertified 28 32 22 24 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_46

private theorem outwardNode_96 : OutwardBoxCertified 24 32 22 24 :=
  outwardBox_splitP outwardNode_97 outwardNode_98

private theorem outwardNode_99 : OutwardBoxCertified 24 32 24 26 :=
  outwardBox_leaf (N:=256) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_47

private theorem outwardNode_95 : OutwardBoxCertified 24 32 22 26 :=
  outwardBox_splitT outwardNode_96 outwardNode_99

private theorem outwardNode_87 : OutwardBoxCertified 16 32 22 26 :=
  outwardBox_splitP outwardNode_88 outwardNode_95

private theorem outwardNode_75 : OutwardBoxCertified 16 32 19 26 :=
  outwardBox_splitT outwardNode_76 outwardNode_87

private theorem outwardNode_39 : OutwardBoxCertified 0 32 19 26 :=
  outwardBox_splitP outwardNode_40 outwardNode_75

private theorem outwardNode_5 : OutwardBoxCertified 0 32 12 26 :=
  outwardBox_splitT outwardNode_6 outwardNode_39

private theorem outwardNode_106 : OutwardBoxCertified 0 4 26 27 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_48

private theorem outwardNode_107 : OutwardBoxCertified 4 8 26 27 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_49

private theorem outwardNode_105 : OutwardBoxCertified 0 8 26 27 :=
  outwardBox_splitP outwardNode_106 outwardNode_107

private theorem outwardNode_110 : OutwardBoxCertified 0 4 27 28 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_50

private theorem outwardNode_111 : OutwardBoxCertified 4 8 27 28 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_51

private theorem outwardNode_109 : OutwardBoxCertified 0 8 27 28 :=
  outwardBox_splitP outwardNode_110 outwardNode_111

private theorem outwardNode_112 : OutwardBoxCertified 0 8 28 29 :=
  outwardBox_leaf (N:=256) (K:=48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_52

private theorem outwardNode_108 : OutwardBoxCertified 0 8 27 29 :=
  outwardBox_splitT outwardNode_109 outwardNode_112

private theorem outwardNode_104 : OutwardBoxCertified 0 8 26 29 :=
  outwardBox_splitT outwardNode_105 outwardNode_108

private theorem outwardNode_114 : OutwardBoxCertified 8 16 26 27 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_53

private theorem outwardNode_116 : OutwardBoxCertified 8 16 27 28 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_54

private theorem outwardNode_117 : OutwardBoxCertified 8 16 28 29 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_55

private theorem outwardNode_115 : OutwardBoxCertified 8 16 27 29 :=
  outwardBox_splitT outwardNode_116 outwardNode_117

private theorem outwardNode_113 : OutwardBoxCertified 8 16 26 29 :=
  outwardBox_splitT outwardNode_114 outwardNode_115

private theorem outwardNode_103 : OutwardBoxCertified 0 16 26 29 :=
  outwardBox_splitP outwardNode_104 outwardNode_113

private theorem outwardNode_121 : OutwardBoxCertified 0 8 29 30 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_56

private theorem outwardNode_122 : OutwardBoxCertified 0 8 30 31 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_57

private theorem outwardNode_120 : OutwardBoxCertified 0 8 29 31 :=
  outwardBox_splitT outwardNode_121 outwardNode_122

private theorem outwardNode_124 : OutwardBoxCertified 0 4 31 33 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_58

private theorem outwardNode_125 : OutwardBoxCertified 4 8 31 33 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_59

private theorem outwardNode_123 : OutwardBoxCertified 0 8 31 33 :=
  outwardBox_splitP outwardNode_124 outwardNode_125

private theorem outwardNode_119 : OutwardBoxCertified 0 8 29 33 :=
  outwardBox_splitT outwardNode_120 outwardNode_123

private theorem outwardNode_128 : OutwardBoxCertified 8 12 29 31 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_60

private theorem outwardNode_129 : OutwardBoxCertified 12 16 29 31 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_61

private theorem outwardNode_127 : OutwardBoxCertified 8 16 29 31 :=
  outwardBox_splitP outwardNode_128 outwardNode_129

private theorem outwardNode_130 : OutwardBoxCertified 8 16 31 33 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_62

private theorem outwardNode_126 : OutwardBoxCertified 8 16 29 33 :=
  outwardBox_splitT outwardNode_127 outwardNode_130

private theorem outwardNode_118 : OutwardBoxCertified 0 16 29 33 :=
  outwardBox_splitP outwardNode_119 outwardNode_126

private theorem outwardNode_102 : OutwardBoxCertified 0 16 26 33 :=
  outwardBox_splitT outwardNode_103 outwardNode_118

private theorem outwardNode_134 : OutwardBoxCertified 16 24 26 27 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_63

private theorem outwardNode_135 : OutwardBoxCertified 16 24 27 29 :=
  outwardBox_leaf (N:=256) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_64

private theorem outwardNode_133 : OutwardBoxCertified 16 24 26 29 :=
  outwardBox_splitT outwardNode_134 outwardNode_135

private theorem outwardNode_137 : OutwardBoxCertified 24 28 26 29 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_65

private theorem outwardNode_138 : OutwardBoxCertified 28 32 26 29 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_66

private theorem outwardNode_136 : OutwardBoxCertified 24 32 26 29 :=
  outwardBox_splitP outwardNode_137 outwardNode_138

private theorem outwardNode_132 : OutwardBoxCertified 16 32 26 29 :=
  outwardBox_splitP outwardNode_133 outwardNode_136

private theorem outwardNode_141 : OutwardBoxCertified 16 24 29 31 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_67

private theorem outwardNode_142 : OutwardBoxCertified 16 24 31 33 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_68

private theorem outwardNode_140 : OutwardBoxCertified 16 24 29 33 :=
  outwardBox_splitT outwardNode_141 outwardNode_142

private theorem outwardNode_144 : OutwardBoxCertified 24 32 29 31 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_69

private theorem outwardNode_145 : OutwardBoxCertified 24 32 31 33 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_70

private theorem outwardNode_143 : OutwardBoxCertified 24 32 29 33 :=
  outwardBox_splitT outwardNode_144 outwardNode_145

private theorem outwardNode_139 : OutwardBoxCertified 16 32 29 33 :=
  outwardBox_splitP outwardNode_140 outwardNode_143

private theorem outwardNode_131 : OutwardBoxCertified 16 32 26 33 :=
  outwardBox_splitT outwardNode_132 outwardNode_139

private theorem outwardNode_101 : OutwardBoxCertified 0 32 26 33 :=
  outwardBox_splitP outwardNode_102 outwardNode_131

private theorem outwardNode_150 : OutwardBoxCertified 0 8 33 35 :=
  outwardBox_leaf (N:=256) (K:=48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_71

private theorem outwardNode_151 : OutwardBoxCertified 0 8 35 37 :=
  outwardBox_leaf (N:=128) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_72

private theorem outwardNode_149 : OutwardBoxCertified 0 8 33 37 :=
  outwardBox_splitT outwardNode_150 outwardNode_151

private theorem outwardNode_153 : OutwardBoxCertified 8 16 33 35 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_73

private theorem outwardNode_154 : OutwardBoxCertified 8 16 35 37 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_74

private theorem outwardNode_152 : OutwardBoxCertified 8 16 33 37 :=
  outwardBox_splitT outwardNode_153 outwardNode_154

private theorem outwardNode_148 : OutwardBoxCertified 0 16 33 37 :=
  outwardBox_splitP outwardNode_149 outwardNode_152

private theorem outwardNode_157 : OutwardBoxCertified 0 8 37 39 :=
  outwardBox_leaf (N:=64) (K:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_75

private theorem outwardNode_158 : OutwardBoxCertified 0 8 39 41 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_76

private theorem outwardNode_156 : OutwardBoxCertified 0 8 37 41 :=
  outwardBox_splitT outwardNode_157 outwardNode_158

private theorem outwardNode_159 : OutwardBoxCertified 8 16 37 41 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_77

private theorem outwardNode_155 : OutwardBoxCertified 0 16 37 41 :=
  outwardBox_splitP outwardNode_156 outwardNode_159

private theorem outwardNode_147 : OutwardBoxCertified 0 16 33 41 :=
  outwardBox_splitT outwardNode_148 outwardNode_155

private theorem outwardNode_162 : OutwardBoxCertified 16 24 33 37 :=
  outwardBox_leaf (N:=256) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_78

private theorem outwardNode_163 : OutwardBoxCertified 24 32 33 37 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_79

private theorem outwardNode_161 : OutwardBoxCertified 16 32 33 37 :=
  outwardBox_splitP outwardNode_162 outwardNode_163

private theorem outwardNode_165 : OutwardBoxCertified 16 24 37 41 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_80

private theorem outwardNode_166 : OutwardBoxCertified 24 32 37 41 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_81

private theorem outwardNode_164 : OutwardBoxCertified 16 32 37 41 :=
  outwardBox_splitP outwardNode_165 outwardNode_166

private theorem outwardNode_160 : OutwardBoxCertified 16 32 33 41 :=
  outwardBox_splitT outwardNode_161 outwardNode_164

private theorem outwardNode_146 : OutwardBoxCertified 0 32 33 41 :=
  outwardBox_splitP outwardNode_147 outwardNode_160

private theorem outwardNode_100 : OutwardBoxCertified 0 32 26 41 :=
  outwardBox_splitT outwardNode_101 outwardNode_146

private theorem outwardNode_4 : OutwardBoxCertified 0 32 12 41 :=
  outwardBox_splitT outwardNode_5 outwardNode_100

private theorem outwardNode_172 : OutwardBoxCertified 0 8 41 44 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_82

private theorem outwardNode_173 : OutwardBoxCertified 8 16 41 44 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_83

private theorem outwardNode_171 : OutwardBoxCertified 0 16 41 44 :=
  outwardBox_splitP outwardNode_172 outwardNode_173

private theorem outwardNode_175 : OutwardBoxCertified 0 8 44 48 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_84

private theorem outwardNode_176 : OutwardBoxCertified 8 16 44 48 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_85

private theorem outwardNode_174 : OutwardBoxCertified 0 16 44 48 :=
  outwardBox_splitP outwardNode_175 outwardNode_176

private theorem outwardNode_170 : OutwardBoxCertified 0 16 41 48 :=
  outwardBox_splitT outwardNode_171 outwardNode_174

private theorem outwardNode_178 : OutwardBoxCertified 0 8 48 55 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_86

private theorem outwardNode_179 : OutwardBoxCertified 8 16 48 55 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_87

private theorem outwardNode_177 : OutwardBoxCertified 0 16 48 55 :=
  outwardBox_splitP outwardNode_178 outwardNode_179

private theorem outwardNode_169 : OutwardBoxCertified 0 16 41 55 :=
  outwardBox_splitT outwardNode_170 outwardNode_177

private theorem outwardNode_182 : OutwardBoxCertified 16 24 41 48 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_88

private theorem outwardNode_183 : OutwardBoxCertified 24 32 41 48 :=
  outwardBox_leaf (N:=128) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_89

private theorem outwardNode_181 : OutwardBoxCertified 16 32 41 48 :=
  outwardBox_splitP outwardNode_182 outwardNode_183

private theorem outwardNode_185 : OutwardBoxCertified 16 24 48 55 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_90

private theorem outwardNode_186 : OutwardBoxCertified 24 32 48 55 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_91

private theorem outwardNode_184 : OutwardBoxCertified 16 32 48 55 :=
  outwardBox_splitP outwardNode_185 outwardNode_186

private theorem outwardNode_180 : OutwardBoxCertified 16 32 41 55 :=
  outwardBox_splitT outwardNode_181 outwardNode_184

private theorem outwardNode_168 : OutwardBoxCertified 0 32 41 55 :=
  outwardBox_splitP outwardNode_169 outwardNode_180

private theorem outwardNode_190 : OutwardBoxCertified 0 8 55 62 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_92

private theorem outwardNode_191 : OutwardBoxCertified 8 16 55 62 :=
  outwardBox_leaf (N:=64) (K:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_93

private theorem outwardNode_189 : OutwardBoxCertified 0 16 55 62 :=
  outwardBox_splitP outwardNode_190 outwardNode_191

private theorem outwardNode_192 : OutwardBoxCertified 0 16 62 70 :=
  outwardBox_leaf (N:=256) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_94

private theorem outwardNode_188 : OutwardBoxCertified 0 16 55 70 :=
  outwardBox_splitT outwardNode_189 outwardNode_192

private theorem outwardNode_195 : OutwardBoxCertified 16 24 55 62 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_95

private theorem outwardNode_196 : OutwardBoxCertified 24 32 55 62 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_96

private theorem outwardNode_194 : OutwardBoxCertified 16 32 55 62 :=
  outwardBox_splitP outwardNode_195 outwardNode_196

private theorem outwardNode_197 : OutwardBoxCertified 16 32 62 70 :=
  outwardBox_leaf (N:=256) (K:=96)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_97

private theorem outwardNode_193 : OutwardBoxCertified 16 32 55 70 :=
  outwardBox_splitT outwardNode_194 outwardNode_197

private theorem outwardNode_187 : OutwardBoxCertified 0 32 55 70 :=
  outwardBox_splitP outwardNode_188 outwardNode_193

private theorem outwardNode_167 : OutwardBoxCertified 0 32 41 70 :=
  outwardBox_splitT outwardNode_168 outwardNode_187

private theorem outwardNode_3 : OutwardBoxCertified 0 32 12 70 :=
  outwardBox_splitT outwardNode_4 outwardNode_167

private theorem outwardNode_202 : OutwardBoxCertified 0 8 70 84 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_98

private theorem outwardNode_203 : OutwardBoxCertified 8 16 70 84 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_99

private theorem outwardNode_201 : OutwardBoxCertified 0 16 70 84 :=
  outwardBox_splitP outwardNode_202 outwardNode_203

private theorem outwardNode_204 : OutwardBoxCertified 0 16 84 99 :=
  outwardBox_leaf (N:=256) (K:=96)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_100

private theorem outwardNode_200 : OutwardBoxCertified 0 16 70 99 :=
  outwardBox_splitT outwardNode_201 outwardNode_204

private theorem outwardNode_207 : OutwardBoxCertified 16 24 70 84 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_101

private theorem outwardNode_208 : OutwardBoxCertified 24 32 70 84 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_102

private theorem outwardNode_206 : OutwardBoxCertified 16 32 70 84 :=
  outwardBox_splitP outwardNode_207 outwardNode_208

private theorem outwardNode_210 : OutwardBoxCertified 16 24 84 99 :=
  outwardBox_leaf (N:=64) (K:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_103

private theorem outwardNode_211 : OutwardBoxCertified 24 32 84 99 :=
  outwardBox_leaf (N:=64) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_104

private theorem outwardNode_209 : OutwardBoxCertified 16 32 84 99 :=
  outwardBox_splitP outwardNode_210 outwardNode_211

private theorem outwardNode_205 : OutwardBoxCertified 16 32 70 99 :=
  outwardBox_splitT outwardNode_206 outwardNode_209

private theorem outwardNode_199 : OutwardBoxCertified 0 32 70 99 :=
  outwardBox_splitP outwardNode_200 outwardNode_205

private theorem outwardNode_214 : OutwardBoxCertified 0 16 99 114 :=
  outwardBox_leaf (N:=128) (K:=48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_105

private theorem outwardNode_215 : OutwardBoxCertified 0 16 114 129 :=
  outwardBox_leaf (N:=128) (K:=48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_106

private theorem outwardNode_213 : OutwardBoxCertified 0 16 99 129 :=
  outwardBox_splitT outwardNode_214 outwardNode_215

private theorem outwardNode_217 : OutwardBoxCertified 16 24 99 129 :=
  outwardBox_leaf (N:=256) (K:=128)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_107

private theorem outwardNode_218 : OutwardBoxCertified 24 32 99 129 :=
  outwardBox_leaf (N:=256) (K:=128)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_108

private theorem outwardNode_216 : OutwardBoxCertified 16 32 99 129 :=
  outwardBox_splitP outwardNode_217 outwardNode_218

private theorem outwardNode_212 : OutwardBoxCertified 0 32 99 129 :=
  outwardBox_splitP outwardNode_213 outwardNode_216

private theorem outwardNode_198 : OutwardBoxCertified 0 32 70 129 :=
  outwardBox_splitT outwardNode_199 outwardNode_212

private theorem outwardNode_2 : OutwardBoxCertified 0 32 12 129 :=
  outwardBox_splitT outwardNode_3 outwardNode_198

private theorem outwardNode_223 : OutwardBoxCertified 0 8 129 158 :=
  outwardBox_leaf (N:=64) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_109

private theorem outwardNode_224 : OutwardBoxCertified 8 16 129 158 :=
  outwardBox_leaf (N:=64) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_110

private theorem outwardNode_222 : OutwardBoxCertified 0 16 129 158 :=
  outwardBox_splitP outwardNode_223 outwardNode_224

private theorem outwardNode_225 : OutwardBoxCertified 0 16 158 187 :=
  outwardBox_leaf (N:=128) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_111

private theorem outwardNode_221 : OutwardBoxCertified 0 16 129 187 :=
  outwardBox_splitT outwardNode_222 outwardNode_225

private theorem outwardNode_228 : OutwardBoxCertified 16 24 129 158 :=
  outwardBox_leaf (N:=64) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_112

private theorem outwardNode_229 : OutwardBoxCertified 24 32 129 158 :=
  outwardBox_leaf (N:=128) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_113

private theorem outwardNode_227 : OutwardBoxCertified 16 32 129 158 :=
  outwardBox_splitP outwardNode_228 outwardNode_229

private theorem outwardNode_231 : OutwardBoxCertified 16 24 158 187 :=
  outwardBox_leaf (N:=64) (K:=32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_114

private theorem outwardNode_232 : OutwardBoxCertified 24 32 158 187 :=
  outwardBox_leaf (N:=64) (K:=40)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_115

private theorem outwardNode_230 : OutwardBoxCertified 16 32 158 187 :=
  outwardBox_splitP outwardNode_231 outwardNode_232

private theorem outwardNode_226 : OutwardBoxCertified 16 32 129 187 :=
  outwardBox_splitT outwardNode_227 outwardNode_230

private theorem outwardNode_220 : OutwardBoxCertified 0 32 129 187 :=
  outwardBox_splitP outwardNode_221 outwardNode_226

private theorem outwardNode_235 : OutwardBoxCertified 0 16 187 216 :=
  outwardBox_leaf (N:=128) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_116

private theorem outwardNode_236 : OutwardBoxCertified 0 16 216 246 :=
  outwardBox_leaf (N:=128) (K:=64)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_117

private theorem outwardNode_234 : OutwardBoxCertified 0 16 187 246 :=
  outwardBox_splitT outwardNode_235 outwardNode_236

private theorem outwardNode_238 : OutwardBoxCertified 16 24 187 246 :=
  outwardBox_leaf (N:=256) (K:=160)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_118

private theorem outwardNode_239 : OutwardBoxCertified 24 32 187 246 :=
  outwardBox_leaf (N:=256) (K:=160)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_119

private theorem outwardNode_237 : OutwardBoxCertified 16 32 187 246 :=
  outwardBox_splitP outwardNode_238 outwardNode_239

private theorem outwardNode_233 : OutwardBoxCertified 0 32 187 246 :=
  outwardBox_splitP outwardNode_234 outwardNode_237

private theorem outwardNode_219 : OutwardBoxCertified 0 32 129 246 :=
  outwardBox_splitT outwardNode_220 outwardNode_233

private theorem outwardNode_1 : OutwardBoxCertified 0 32 12 246 :=
  outwardBox_splitT outwardNode_2 outwardNode_219

private theorem outwardNode_244 : OutwardBoxCertified 0 8 246 304 :=
  outwardBox_leaf (N:=64) (K:=40)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_120

private theorem outwardNode_245 : OutwardBoxCertified 8 16 246 304 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_121

private theorem outwardNode_243 : OutwardBoxCertified 0 16 246 304 :=
  outwardBox_splitP outwardNode_244 outwardNode_245

private theorem outwardNode_246 : OutwardBoxCertified 0 16 304 363 :=
  outwardBox_leaf (N:=256) (K:=160)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_122

private theorem outwardNode_242 : OutwardBoxCertified 0 16 246 363 :=
  outwardBox_splitT outwardNode_243 outwardNode_246

private theorem outwardNode_249 : OutwardBoxCertified 16 24 246 304 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_123

private theorem outwardNode_250 : OutwardBoxCertified 24 32 246 304 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_124

private theorem outwardNode_248 : OutwardBoxCertified 16 32 246 304 :=
  outwardBox_splitP outwardNode_249 outwardNode_250

private theorem outwardNode_252 : OutwardBoxCertified 16 24 304 363 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_125

private theorem outwardNode_253 : OutwardBoxCertified 24 32 304 363 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_126

private theorem outwardNode_251 : OutwardBoxCertified 16 32 304 363 :=
  outwardBox_splitP outwardNode_252 outwardNode_253

private theorem outwardNode_247 : OutwardBoxCertified 16 32 246 363 :=
  outwardBox_splitT outwardNode_248 outwardNode_251

private theorem outwardNode_241 : OutwardBoxCertified 0 32 246 363 :=
  outwardBox_splitP outwardNode_242 outwardNode_247

private theorem outwardNode_256 : OutwardBoxCertified 0 16 363 421 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_127

private theorem outwardNode_257 : OutwardBoxCertified 0 16 421 480 :=
  outwardBox_leaf (N:=128) (K:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_128

private theorem outwardNode_255 : OutwardBoxCertified 0 16 363 480 :=
  outwardBox_splitT outwardNode_256 outwardNode_257

private theorem outwardNode_259 : OutwardBoxCertified 16 24 363 480 :=
  outwardBox_leaf (N:=256) (K:=160)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_129

private theorem outwardNode_260 : OutwardBoxCertified 24 32 363 480 :=
  outwardBox_leaf (N:=512) (K:=384)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) outwardLeaf_130

private theorem outwardNode_258 : OutwardBoxCertified 16 32 363 480 :=
  outwardBox_splitP outwardNode_259 outwardNode_260

private theorem outwardNode_254 : OutwardBoxCertified 0 32 363 480 :=
  outwardBox_splitP outwardNode_255 outwardNode_258

private theorem outwardNode_240 : OutwardBoxCertified 0 32 246 480 :=
  outwardBox_splitT outwardNode_241 outwardNode_254

theorem outward_compact_box : OutwardBoxCertified 0 32 12 480 :=
  outwardBox_splitT outwardNode_1 outwardNode_240

/-- The sharp outward derivative cap throughout the complete compact
high-intensity window. Every terminal integer certificate is kernel-checked. -/
theorem outward_high_intensity_through_60 {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 512≤(n:ℝ)*p) (hT : a*((n:ℝ)*p)≤60) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  by_cases lo : a*((n:ℝ)*p)≤3/2
  · exact outward_tau_three_halves_sharp hn hp hp' ha hB lo
  apply outward_compact_box hn hp hp' ha hB
  · norm_num
    exact ⟨hp.le,hp'⟩
  · norm_num
    exact ⟨le_of_not_ge lo,hT⟩

#print axioms outward_compact_box
#print axioms outward_high_intensity_through_60
end SharpKL
