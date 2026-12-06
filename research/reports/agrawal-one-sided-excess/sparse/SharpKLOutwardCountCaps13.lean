import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox315 : OutwardCountBox := ⟨0,8192,68096,85504,11776,16384⟩
def outCapTree315 : OutwardCountTree := (.splitQ 76800 (.splitP 6144 (.splitA 14080 (.splitQ 72448 (.splitP 4608 (.splitA 12928 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf)) .skip) (.splitP 3072 (.splitA 12928 .leaf .leaf) .leaf)) (.splitQ 72448 (.splitP 4608 (.splitP 2304 .leaf .leaf) .skip) (.splitP 3072 (.splitA 15232 .leaf .leaf) .leaf))) .skip) (.splitP 6144 (.splitA 14080 (.splitP 3072 (.splitQ 81152 (.splitA 12928 .leaf .leaf) (.splitA 12928 .leaf .leaf)) (.splitP 5376 (.splitQ 81152 .leaf .leaf) .skip)) (.splitQ 81152 (.splitP 3072 .leaf .leaf) (.splitP 3072 .leaf .leaf))) .skip))
theorem outCapPass315 : outCapTree315.check outCapBox315=true := by
  decide +kernel
theorem outCapCert315 : outCapBox315.Certified :=
  outward_count_tree_sound outCapTree315 outCapPass315

def outCapBox320 : OutwardCountBox := ⟨0,8192,85504,97024,4096,4864⟩
def outCapTree320 : OutwardCountTree := (.splitP 6144 (.splitP 3072 (.splitA 4480 (.splitQ 91136 (.splitA 4288 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 4288 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitQ 91136 (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)))) (.splitA 4480 (.splitQ 91136 (.splitA 4288 (.splitP 4608 .leaf .leaf) (.splitP 4608 .leaf .leaf)) (.splitP 4608 (.splitA 4288 .leaf .leaf) .leaf)) (.splitQ 91136 (.splitP 4608 (.splitA 4672 .leaf .leaf) .leaf) (.splitP 4608 (.splitQ 93952 .leaf .leaf) .leaf)))) .skip)
theorem outCapPass320 : outCapTree320.check outCapBox320=true := by
  decide +kernel
theorem outCapCert320 : outCapBox320.Certified :=
  outward_count_tree_sound outCapTree320 outCapPass320

def outCapBox321 : OutwardCountBox := ⟨0,8192,97024,108544,4096,4864⟩
def outCapTree321 : OutwardCountTree := (.splitP 4096 (.splitA 4480 (.splitQ 102656 (.splitP 2048 (.splitA 4288 (.splitQ 99840 .leaf .leaf) (.splitQ 99840 .leaf .leaf)) (.splitA 4288 .leaf .leaf)) (.splitP 2048 (.splitA 4288 (.splitQ 105472 .leaf .leaf) .leaf) (.splitA 4288 .leaf .leaf))) (.splitQ 102656 (.splitP 2048 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) (.splitP 2048 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)))) (.splitP 7168 (.splitA 4480 (.splitQ 102656 (.splitP 6400 (.splitA 4288 .leaf .leaf) .skip) (.splitP 5632 .leaf .leaf)) (.splitQ 102656 (.splitP 6400 .leaf .skip) (.splitP 5632 .leaf .leaf))) .skip))
theorem outCapPass321 : outCapTree321.check outCapBox321=true := by
  decide +kernel
theorem outCapCert321 : outCapBox321.Certified :=
  outward_count_tree_sound outCapTree321 outCapPass321

def outCapBox322 : OutwardCountBox := ⟨0,8192,85504,108544,4864,5632⟩
def outCapTree322 : OutwardCountTree := (.splitQ 97024 (.splitP 6144 (.splitP 3072 (.splitQ 91136 (.splitA 5248 (.splitP 1536 (.splitA 5056 .leaf .leaf) (.splitQ 88320 .leaf .leaf)) (.splitP 1536 (.splitQ 88320 .leaf .leaf) (.splitQ 88320 .leaf .leaf))) (.splitA 5248 (.splitP 1536 (.splitQ 93952 .leaf .leaf) (.splitQ 93952 .leaf .leaf)) (.splitP 1536 (.splitQ 93952 .leaf .leaf) .leaf))) (.splitQ 91136 (.splitA 5248 (.splitP 4608 .leaf .leaf) (.splitP 4608 .leaf .leaf)) (.splitA 5248 (.splitP 4608 .leaf .leaf) (.splitP 4608 .leaf .leaf)))) .skip) (.splitP 4096 (.splitQ 102656 (.splitA 5248 (.splitP 2048 (.splitA 5056 .leaf .leaf) (.splitQ 99840 .leaf .leaf)) (.splitP 2048 (.splitQ 99840 .leaf .leaf) .leaf)) (.splitA 5248 (.splitP 2048 (.splitA 5056 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 7168 (.splitQ 102656 (.splitP 6400 (.splitA 5248 .leaf .leaf) .skip) (.splitA 5248 .leaf .leaf)) .skip)))
theorem outCapPass322 : outCapTree322.check outCapBox322=true := by
  decide +kernel
theorem outCapCert322 : outCapBox322.Certified :=
  outward_count_tree_sound outCapTree322 outCapPass322

def outCapBox323 : OutwardCountBox := ⟨0,8192,85504,108544,5632,7168⟩
def outCapTree323 : OutwardCountTree := (.splitQ 97024 (.splitP 6144 (.splitA 6400 (.splitP 3072 (.splitQ 91136 (.splitA 6016 (.splitP 1536 (.splitQ 88320 .leaf .leaf) .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 6016 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitQ 91136 (.splitA 6016 (.splitP 4608 .leaf .leaf) .leaf) (.splitA 6016 (.splitP 4608 .leaf .leaf) .leaf))) (.splitP 3072 (.splitQ 91136 (.splitA 6784 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 6784 (.splitP 1536 .leaf .leaf) .leaf)) (.splitQ 91136 (.splitA 6784 .leaf .leaf) (.splitA 6784 .leaf .leaf)))) .skip) (.splitP 4096 (.splitA 6400 (.splitQ 102656 (.splitP 2048 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitP 2048 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf))) (.splitQ 102656 (.splitP 2048 (.splitA 6784 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 7168 (.splitA 6400 (.splitQ 102656 (.splitP 6400 (.splitA 6016 .leaf .leaf) .skip) (.splitA 6016 .leaf .leaf)) (.splitQ 102656 .leaf .leaf)) .skip)))
theorem outCapPass323 : outCapTree323.check outCapBox323=true := by
  decide +kernel
theorem outCapCert323 : outCapBox323.Certified :=
  outward_count_tree_sound outCapTree323 outCapPass323

def outCapBox326 : OutwardCountBox := ⟨0,8192,85504,108544,7168,9472⟩
def outCapTree326 : OutwardCountTree := (.splitQ 97024 (.splitP 6144 (.splitA 8320 (.splitP 3072 (.splitQ 91136 (.splitA 7744 (.splitP 1536 .leaf .leaf) .leaf) (.splitA 7744 (.splitP 1536 .leaf .leaf) .leaf)) (.splitQ 91136 (.splitA 7744 .leaf .leaf) (.splitA 7744 .leaf .leaf))) (.splitP 3072 (.splitQ 91136 (.splitA 8896 .leaf .leaf) (.splitA 8896 .leaf .leaf)) (.splitQ 91136 .leaf .leaf))) .skip) (.splitA 8320 (.splitP 4096 (.splitQ 102656 (.splitP 2048 (.splitA 7744 .leaf .leaf) (.splitA 7744 .leaf .leaf)) (.splitP 2048 (.splitA 7744 .leaf .leaf) .leaf)) (.splitP 7168 (.splitQ 102656 .leaf .leaf) .skip)) (.splitP 4096 (.splitQ 102656 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 7168 (.splitQ 102656 .leaf .leaf) .skip))))
theorem outCapPass326 : outCapTree326.check outCapBox326=true := by
  decide +kernel
theorem outCapCert326 : outCapBox326.Certified :=
  outward_count_tree_sound outCapTree326 outCapPass326

def outCapBox327 : OutwardCountBox := ⟨0,8192,85504,108544,9472,11776⟩
def outCapTree327 : OutwardCountTree := (.splitQ 97024 (.splitP 6144 (.splitP 3072 (.splitQ 91136 (.splitA 10624 (.splitP 1536 .leaf .leaf) .leaf) (.splitA 10624 .leaf .leaf)) (.splitQ 91136 (.splitA 10624 .leaf .leaf) (.splitA 10624 .leaf .leaf))) .skip) (.splitP 4096 (.splitQ 102656 (.splitA 10624 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 10624 (.splitP 2048 .leaf .leaf) .leaf)) (.splitP 7168 (.splitQ 102656 (.splitP 6400 (.splitA 10624 .leaf .leaf) .skip) (.splitA 10624 .leaf .leaf)) .skip)))
theorem outCapPass327 : outCapTree327.check outCapBox327=true := by
  decide +kernel
theorem outCapCert327 : outCapBox327.Certified :=
  outward_count_tree_sound outCapTree327 outCapPass327

def outCapBox328 : OutwardCountBox := ⟨0,8192,85504,108544,11776,16384⟩
def outCapTree328 : OutwardCountTree := (.splitQ 97024 (.splitP 6144 (.splitA 14080 (.splitQ 91136 (.splitP 3072 (.splitA 12928 .leaf .leaf) (.splitA 12928 .leaf .leaf)) (.splitP 3072 (.splitA 12928 .leaf .leaf) (.splitA 12928 .leaf .leaf))) (.splitQ 91136 (.splitP 3072 (.splitA 15232 .leaf .leaf) .leaf) (.splitP 3072 (.splitA 15232 .leaf .leaf) .leaf))) .skip) (.splitA 14080 (.splitP 4096 (.splitQ 102656 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 7168 (.splitQ 102656 .leaf .leaf) .skip)) (.splitP 4096 (.splitQ 102656 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 7168 (.splitQ 102656 .leaf .leaf) .skip))))
theorem outCapPass328 : outCapTree328.check outCapBox328=true := by
  decide +kernel
theorem outCapCert328 : outCapBox328.Certified :=
  outward_count_tree_sound outCapTree328 outCapPass328

def outCapBox332 : OutwardCountBox := ⟨0,8192,108544,123904,4096,5632⟩
def outCapTree332 : OutwardCountTree := (.splitA 4864 (.splitP 4096 (.splitA 4480 (.splitQ 116224 (.splitP 2048 (.splitA 4288 (.splitQ 112384 .leaf .leaf) (.splitQ 112384 .leaf .leaf)) (.splitQ 112384 .leaf .leaf)) (.splitP 2048 (.splitA 4288 (.splitQ 120064 .leaf .leaf) .leaf) (.splitA 4288 .leaf .leaf))) (.splitQ 116224 (.splitP 2048 (.splitQ 112384 .leaf .leaf) (.splitQ 112384 .leaf .leaf)) (.splitP 2048 (.splitQ 120064 .leaf .leaf) (.splitQ 120064 .leaf .leaf)))) (.splitQ 116224 (.splitP 7168 (.splitA 4480 (.splitP 5632 .leaf .leaf) (.splitP 5632 .leaf .leaf)) .skip) (.splitA 4480 (.splitP 6144 (.splitQ 120064 .leaf .leaf) .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitQ 116224 (.splitA 5248 (.splitP 2048 (.splitQ 112384 .leaf .leaf) (.splitQ 112384 .leaf .leaf)) (.splitP 2048 (.splitQ 112384 .leaf .leaf) .leaf)) (.splitA 5248 (.splitP 2048 (.splitQ 120064 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 116224 (.splitP 7168 (.splitA 5248 (.splitP 5632 .leaf .leaf) .leaf) .skip) (.splitP 6144 (.splitA 5248 .leaf .leaf) .leaf))))
theorem outCapPass332 : outCapTree332.check outCapBox332=true := by
  decide +kernel
theorem outCapCert332 : outCapBox332.Certified :=
  outward_count_tree_sound outCapTree332 outCapPass332

def outCapBox333 : OutwardCountBox := ⟨0,8192,123904,139264,4096,5632⟩
def outCapTree333 : OutwardCountTree := (.splitA 4864 (.splitP 4096 (.splitA 4480 (.splitQ 131584 (.splitP 2048 (.splitA 4288 .leaf .leaf) (.splitA 4288 .leaf .leaf)) (.splitP 2048 (.splitA 4288 .leaf .leaf) .leaf)) (.splitQ 131584 (.splitP 2048 (.splitQ 127744 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 131584 (.splitA 4480 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)) (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)))) (.splitP 4096 (.splitQ 131584 (.splitA 5248 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 2048 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf))) (.splitQ 131584 (.splitP 6144 (.splitA 5248 .leaf .leaf) .leaf) (.splitP 6144 (.splitA 5248 .leaf .leaf) .leaf))))
theorem outCapPass333 : outCapTree333.check outCapBox333=true := by
  decide +kernel
theorem outCapCert333 : outCapBox333.Certified :=
  outward_count_tree_sound outCapTree333 outCapPass333

def outCapBox334 : OutwardCountBox := ⟨0,8192,108544,139264,5632,7168⟩
def outCapTree334 : OutwardCountTree := (.splitQ 123904 (.splitP 4096 (.splitA 6400 (.splitQ 116224 (.splitP 2048 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitP 2048 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf))) (.splitQ 116224 (.splitP 2048 (.splitA 6784 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 6400 (.splitQ 116224 (.splitP 7168 (.splitA 6016 .leaf .leaf) .skip) (.splitP 6144 .leaf .leaf)) (.splitQ 116224 (.splitP 7168 (.splitP 5632 .leaf .leaf) .skip) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitA 6400 (.splitQ 131584 (.splitP 2048 (.splitA 6016 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 131584 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 6400 (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)) (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass334 : outCapTree334.check outCapBox334=true := by
  decide +kernel
theorem outCapCert334 : outCapBox334.Certified :=
  outward_count_tree_sound outCapTree334 outCapPass334

def outCapBox337 : OutwardCountBox := ⟨0,8192,108544,139264,7168,9472⟩
def outCapTree337 : OutwardCountTree := (.splitQ 123904 (.splitP 4096 (.splitA 8320 (.splitQ 116224 (.splitP 2048 (.splitA 7744 .leaf .leaf) (.splitA 7744 .leaf .leaf)) (.splitP 2048 (.splitA 7744 .leaf .leaf) .leaf)) (.splitQ 116224 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8320 (.splitQ 116224 (.splitP 7168 (.splitA 7744 .leaf .leaf) .skip) (.splitP 6144 .leaf .leaf)) (.splitQ 116224 (.splitP 7168 .leaf .skip) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitA 8320 (.splitQ 131584 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 131584 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8320 (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)) (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass337 : outCapTree337.check outCapBox337=true := by
  decide +kernel
theorem outCapCert337 : outCapBox337.Certified :=
  outward_count_tree_sound outCapTree337 outCapPass337

end SharpKL
