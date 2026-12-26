import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox151 : OutwardCountBox := ⟨0,8192,62464,120576,1792,2224⟩
def outCapTree151 : OutwardCountTree := (.splitQ 76800 .leaf (.splitQ 109568 (.splitQ 84992 .leaf (.splitP 6144 (.splitQ 103424 .leaf .leaf) (.splitQ 97280 .skip .leaf))) (.splitP 4096 .leaf (.splitA 2000 .leaf (.splitP 6144 .leaf .leaf)))))
theorem outCapPass151 : outCapTree151.check outCapBox151=true := by
  decide +kernel
theorem outCapCert151 : outCapBox151.Certified :=
  outward_count_tree_sound outCapTree151 outCapPass151

def outCapBox154 : OutwardCountBox := ⟨0,8192,62464,94976,2224,3520⟩
def outCapTree154 : OutwardCountTree := (.splitP 6144 (.splitA 3184 (.splitQ 86784 (.splitA 2464 .leaf (.splitQ 80640 (.splitA 2992 (.splitQ 76032 .leaf .leaf) (.splitQ 76032 .leaf .leaf)) (.splitA 2992 (.splitA 2848 .leaf .leaf) (.splitP 3072 .leaf .leaf)))) (.splitA 2944 (.splitA 2752 (.splitA 2608 .leaf .leaf) (.splitP 3072 .leaf .leaf)) (.splitP 3072 (.splitQ 90880 .leaf .leaf) (.splitQ 90880 .leaf .leaf)))) (.splitQ 78592 (.splitQ 74496 (.splitP 4608 (.splitQ 71424 .leaf .leaf) .skip) (.splitP 3072 .leaf .leaf)) (.splitQ 86784 (.splitP 3072 (.splitQ 82688 .leaf (.splitA 3344 .leaf .leaf)) (.splitP 5376 (.splitQ 82688 .leaf .leaf) .skip)) (.splitP 3072 (.splitQ 90880 (.splitA 3344 .leaf .leaf) (.splitA 3344 .leaf .leaf)) (.splitQ 90880 (.splitA 3344 .leaf .leaf) (.splitA 3344 .leaf .leaf)))))) .skip)
theorem outCapPass154 : outCapTree154.check outCapBox154=true := by
  decide +kernel
theorem outCapCert154 : outCapBox154.Certified :=
  outward_count_tree_sound outCapTree154 outCapPass154

def outCapBox155 : OutwardCountBox := ⟨0,8192,94976,105984,2224,3520⟩
def outCapTree155 : OutwardCountTree := (.splitA 2864 (.splitA 2544 (.splitP 4096 .leaf (.splitP 7168 (.splitA 2384 .leaf .leaf) .skip)) (.splitP 4096 (.splitP 2048 (.splitA 2704 .leaf .leaf) (.splitA 2704 .leaf .leaf)) (.splitP 7168 (.splitA 2704 .leaf (.splitQ 100352 .leaf .leaf)) .skip))) (.splitP 4096 (.splitA 3184 (.splitP 2048 (.splitQ 100352 .leaf (.splitA 3024 .leaf .leaf)) (.splitQ 100352 (.splitA 3024 .leaf .leaf) (.splitA 3024 .leaf .leaf))) (.splitP 2048 (.splitQ 100352 (.splitA 3344 .leaf .leaf) (.splitA 3344 .leaf .leaf)) (.splitQ 100352 (.splitA 3344 .leaf .leaf) (.splitA 3344 .leaf .leaf)))) (.splitP 7168 (.splitA 3184 (.splitQ 100352 (.splitP 6400 (.splitA 3024 .leaf .leaf) .skip) (.splitA 3024 .leaf .leaf)) (.splitQ 100352 (.splitP 6400 (.splitA 3344 .leaf .leaf) .skip) (.splitA 3344 .leaf .leaf))) .skip)))
theorem outCapPass155 : outCapTree155.check outCapBox155=true := by
  decide +kernel
theorem outCapCert155 : outCapBox155.Certified :=
  outward_count_tree_sound outCapTree155 outCapPass155

def outCapBox157 : OutwardCountBox := ⟨0,8192,105984,120576,2224,2864⟩
def outCapTree157 : OutwardCountTree := (.splitP 4096 (.splitA 2544 (.splitQ 113152 (.splitA 2384 .leaf .leaf) (.splitA 2384 .leaf (.splitP 2048 .leaf .leaf))) (.splitQ 113152 (.splitP 2048 (.splitA 2704 .leaf .leaf) (.splitA 2704 .leaf .leaf)) (.splitP 2048 (.splitA 2704 .leaf .leaf) (.splitA 2704 .leaf .leaf)))) (.splitA 2544 (.splitQ 113152 (.splitP 7168 (.splitA 2384 .leaf .leaf) .skip) (.splitP 6144 (.splitA 2384 .leaf .leaf) (.splitP 7680 .leaf .skip))) (.splitQ 113152 (.splitP 7168 (.splitA 2704 .leaf (.splitP 5632 .leaf .leaf)) .skip) (.splitP 6144 (.splitA 2704 .leaf .leaf) (.splitP 7680 .leaf .skip)))))
theorem outCapPass157 : outCapTree157.check outCapBox157=true := by
  decide +kernel
theorem outCapCert157 : outCapBox157.Certified :=
  outward_count_tree_sound outCapTree157 outCapPass157

def outCapBox158 : OutwardCountBox := ⟨0,8192,105984,120576,2864,3520⟩
def outCapTree158 : OutwardCountTree := (.splitP 4096 (.splitA 3184 (.splitQ 113152 (.splitP 2048 (.splitA 3024 .leaf .leaf) (.splitA 3024 .leaf .leaf)) (.splitP 2048 (.splitA 3024 .leaf (.splitQ 116736 .leaf .leaf)) (.splitA 3024 .leaf .leaf))) (.splitQ 113152 (.splitP 2048 (.splitA 3344 (.splitQ 109568 .leaf .leaf) (.splitQ 109568 .leaf .leaf)) (.splitA 3344 .leaf (.splitQ 109568 .leaf .leaf))) (.splitP 2048 (.splitA 3344 (.splitQ 116736 .leaf .leaf) (.splitQ 116736 .leaf .leaf)) (.splitA 3344 (.splitQ 116736 .leaf .leaf) (.splitQ 116736 .leaf .leaf))))) (.splitA 3184 (.splitQ 113152 (.splitP 7168 (.splitA 3024 (.splitP 5632 .leaf .leaf) (.splitP 5632 .leaf .leaf)) .skip) (.splitP 6144 (.splitA 3024 .leaf .leaf) (.splitP 7680 .leaf .skip))) (.splitQ 113152 (.splitP 7168 (.splitA 3344 (.splitP 5632 .leaf .leaf) (.splitP 5632 .leaf .leaf)) .skip) (.splitP 6144 (.splitA 3344 .leaf .leaf) .leaf))))
theorem outCapPass158 : outCapTree158.check outCapBox158=true := by
  decide +kernel
theorem outCapCert158 : outCapBox158.Certified :=
  outward_count_tree_sound outCapTree158 outCapPass158

def outCapBox160 : OutwardCountBox := ⟨0,8192,120576,140032,1792,2656⟩
def outCapTree160 : OutwardCountTree := (.splitA 2224 (.splitP 4096 (.splitA 2112 (.splitA 2032 (.splitQ 130304 .leaf .leaf) (.splitQ 130304 .leaf .leaf)) (.splitQ 130304 .leaf .leaf)) (.splitA 2000 (.splitQ 130304 .leaf (.splitP 6144 .leaf .leaf)) (.splitQ 130304 (.splitP 6144 .leaf .leaf) (.splitP 6144 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf))))) (.splitP 4096 (.splitA 2432 (.splitQ 130304 (.splitP 2048 .leaf .leaf) (.splitP 2048 (.splitA 2320 .leaf .leaf) (.splitA 2320 .leaf .leaf))) (.splitQ 130304 (.splitP 2048 (.splitA 2544 .leaf .leaf) (.splitQ 125440 .leaf .leaf)) (.splitP 2048 (.splitA 2544 .leaf .leaf) (.splitA 2544 .leaf .leaf)))) (.splitA 2432 (.splitQ 130304 (.splitP 6144 (.splitQ 125440 .leaf .leaf) .leaf) (.splitP 6144 (.splitQ 135168 .leaf .leaf) (.splitA 2320 .leaf .leaf))) (.splitQ 130304 (.splitP 6144 (.splitQ 125440 .leaf .leaf) (.splitQ 125440 .leaf .leaf)) (.splitP 6144 (.splitA 2544 .leaf .leaf) (.splitA 2544 .leaf .leaf))))))
theorem outCapPass160 : outCapTree160.check outCapBox160=true := by
  decide +kernel
theorem outCapCert160 : outCapBox160.Certified :=
  outward_count_tree_sound outCapTree160 outCapPass160

def outCapBox162 : OutwardCountBox := ⟨0,8192,120576,140032,2656,3088⟩
def outCapTree162 : OutwardCountTree := (.splitP 4096 (.splitQ 130304 (.splitA 2864 (.splitP 2048 (.splitQ 125440 .leaf .leaf) (.splitQ 125440 .leaf .leaf)) (.splitP 2048 (.splitQ 125440 (.splitA 2976 .leaf .leaf) (.splitA 2976 .leaf .leaf)) (.splitQ 125440 .leaf .leaf))) (.splitA 2864 (.splitP 2048 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)) (.splitP 2048 (.splitQ 135168 (.splitA 2976 .leaf .leaf) (.splitA 2976 .leaf .leaf)) (.splitQ 135168 .leaf .leaf)))) (.splitQ 130304 (.splitA 2864 (.splitP 6144 (.splitQ 125440 .leaf .leaf) .leaf) (.splitP 6144 (.splitQ 125440 .leaf .leaf) (.splitQ 125440 .leaf .leaf))) (.splitP 6144 (.splitA 2864 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)) (.splitA 2864 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)))))
theorem outCapPass162 : outCapTree162.check outCapBox162=true := by
  decide +kernel
theorem outCapCert162 : outCapBox162.Certified :=
  outward_count_tree_sound outCapTree162 outCapPass162

def outCapBox163 : OutwardCountBox := ⟨0,8192,120576,140032,3088,3520⟩
def outCapTree163 : OutwardCountTree := (.splitP 4096 (.splitQ 130304 (.splitA 3296 (.splitP 2048 (.splitQ 125440 .leaf .leaf) (.splitQ 125440 .leaf .leaf)) (.splitP 2048 (.splitQ 125440 (.splitA 3408 .leaf .leaf) .leaf) (.splitQ 125440 .leaf .leaf))) (.splitA 3296 (.splitP 2048 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)) (.splitP 2048 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)))) (.splitQ 130304 (.splitP 6144 (.splitA 3296 (.splitQ 125440 .leaf .leaf) (.splitQ 125440 .leaf .leaf)) (.splitA 3296 .leaf .leaf)) (.splitP 6144 (.splitA 3296 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)) (.splitA 3296 .leaf .leaf))))
theorem outCapPass163 : outCapTree163.check outCapBox163=true := by
  decide +kernel
theorem outCapCert163 : outCapBox163.Certified :=
  outward_count_tree_sound outCapTree163 outCapPass163

def outCapBox167 : OutwardCountBox := ⟨0,6144,62464,81664,3520,4096⟩
def outCapTree167 : OutwardCountTree := (.splitQ 71936 (.splitP 4608 (.splitA 3808 (.splitQ 67072 .leaf (.splitP 2304 .leaf .leaf)) (.splitQ 67072 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf))) .skip) (.splitP 3072 (.splitA 3808 (.splitQ 76800 .leaf (.splitP 1536 .leaf .leaf)) (.splitQ 76800 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitP 5376 (.splitA 3808 (.splitQ 76800 .leaf .leaf) (.splitQ 76800 .leaf (.splitA 3952 .leaf .leaf))) .skip)))
theorem outCapPass167 : outCapTree167.check outCapBox167=true := by
  decide +kernel
theorem outCapCert167 : outCapBox167.Certified :=
  outward_count_tree_sound outCapTree167 outCapPass167

def outCapBox168 : OutwardCountBox := ⟨0,6144,81664,101120,3520,4096⟩
def outCapTree168 : OutwardCountTree := (.splitQ 91392 (.splitP 3072 (.splitA 3808 (.splitQ 86528 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitQ 86528 (.splitP 1536 (.splitA 3952 .leaf .leaf) .leaf) (.splitP 1536 (.splitA 3952 .leaf .leaf) (.splitA 3952 .leaf .leaf)))) (.splitA 3808 (.splitQ 86528 (.splitP 5376 (.splitA 3664 .leaf .leaf) .skip) (.splitP 4608 .leaf .leaf)) (.splitQ 86528 (.splitP 5376 (.splitA 3952 .leaf .leaf) .skip) (.splitP 4608 .leaf .leaf)))) (.splitP 3072 (.splitA 3808 (.splitQ 96256 (.splitP 1536 (.splitA 3664 .leaf .leaf) .leaf) (.splitP 1536 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf))) (.splitQ 96256 (.splitP 1536 (.splitA 3952 .leaf .leaf) (.splitA 3952 .leaf .leaf)) (.splitP 1536 (.splitA 3952 .leaf .leaf) .leaf))) (.splitA 3808 (.splitQ 96256 (.splitP 4608 .leaf .leaf) (.splitP 4608 .leaf .leaf)) (.splitQ 96256 (.splitP 4608 .leaf .leaf) (.splitP 4608 .leaf .leaf)))))
theorem outCapPass168 : outCapTree168.check outCapBox168=true := by
  decide +kernel
theorem outCapCert168 : outCapBox168.Certified :=
  outward_count_tree_sound outCapTree168 outCapPass168

def outCapBox169 : OutwardCountBox := ⟨6144,8192,62464,101120,3520,4096⟩
def outCapTree169 : OutwardCountTree := .skip
theorem outCapPass169 : outCapTree169.check outCapBox169=true := by
  decide +kernel
theorem outCapCert169 : outCapBox169.Certified :=
  outward_count_tree_sound outCapTree169 outCapPass169

def outCapBox171 : OutwardCountBox := ⟨0,8192,101120,120576,3520,4096⟩
def outCapTree171 : OutwardCountTree := (.splitP 4096 (.splitQ 110848 (.splitA 3808 (.splitP 2048 (.splitQ 105984 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf)) (.splitQ 105984 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf))) (.splitP 2048 (.splitQ 105984 (.splitA 3952 .leaf .leaf) (.splitA 3952 .leaf .leaf)) (.splitQ 105984 (.splitA 3952 .leaf .leaf) (.splitA 3952 .leaf .leaf)))) (.splitA 3808 (.splitP 2048 (.splitQ 115712 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf)) (.splitQ 115712 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf))) (.splitP 2048 (.splitQ 115712 (.splitA 3952 .leaf .leaf) (.splitA 3952 .leaf .leaf)) (.splitQ 115712 .leaf .leaf)))) (.splitQ 110848 (.splitP 7168 (.splitA 3808 (.splitQ 105984 (.splitP 5632 .leaf .leaf) (.splitP 5632 .leaf .leaf)) (.splitQ 105984 (.splitP 5632 .leaf .leaf) (.splitP 5632 .leaf .leaf))) .skip) (.splitA 3808 (.splitP 6144 (.splitQ 115712 .leaf .leaf) .leaf) (.splitP 6144 (.splitQ 115712 .leaf .leaf) .leaf))))
theorem outCapPass171 : outCapTree171.check outCapBox171=true := by
  decide +kernel
theorem outCapCert171 : outCapBox171.Certified :=
  outward_count_tree_sound outCapTree171 outCapPass171

end SharpKL
