import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox295 : OutwardCountBox := ⟨0,4608,55040,68096,8704,10240⟩
def outCapTree295 : OutwardCountTree := (.splitQ 61440 (.splitA 9472 (.splitQ 58112 (.splitP 2304 (.splitA 9088 .leaf .leaf) .leaf) (.splitP 2304 (.splitA 9088 .leaf .leaf) .leaf)) (.splitQ 58112 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf))) (.splitA 9472 (.splitQ 64768 (.splitP 2304 (.splitA 9088 .leaf .leaf) .leaf) (.splitP 2304 .leaf .leaf)) (.splitQ 64768 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf))))
theorem outCapPass295 : outCapTree295.check outCapBox295=true := by
  decide +kernel
theorem outCapCert295 : outCapBox295.Certified :=
  outward_count_tree_sound outCapTree295 outCapPass295

def outCapBox296 : OutwardCountBox := ⟨0,4608,55040,68096,10240,16384⟩
def outCapTree296 : OutwardCountTree := (.splitA 13312 (.splitQ 61440 (.splitA 11776 (.splitQ 58112 (.splitA 11008 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf)) (.splitA 11008 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf))) (.splitQ 58112 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf))) (.splitA 11776 (.splitQ 64768 (.splitA 11008 (.splitP 2304 .leaf .leaf) .leaf) (.splitP 2304 (.splitA 11008 .leaf .leaf) .leaf)) (.splitQ 64768 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf)))) (.splitQ 61440 (.splitA 14848 (.splitQ 58112 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf)) (.splitQ 58112 .leaf .leaf)) (.splitA 14848 (.splitQ 64768 (.splitP 2304 .leaf .leaf) (.splitP 2304 .leaf .leaf)) (.splitQ 64768 .leaf .leaf))))
theorem outCapPass296 : outCapTree296.check outCapBox296=true := by
  decide +kernel
theorem outCapCert296 : outCapBox296.Certified :=
  outward_count_tree_sound outCapTree296 outCapPass296

def outCapBox297 : OutwardCountBox := ⟨4608,6144,16384,68096,4096,16384⟩
def outCapTree297 : OutwardCountTree := .skip
theorem outCapPass297 : outCapTree297.check outCapBox297=true := by
  decide +kernel
theorem outCapCert297 : outCapBox297.Certified :=
  outward_count_tree_sound outCapTree297 outCapPass297

def outCapBox298 : OutwardCountBox := ⟨6144,8192,16384,68096,4096,16384⟩
def outCapTree298 : OutwardCountTree := .skip
theorem outCapPass298 : outCapTree298.check outCapBox298=true := by
  decide +kernel
theorem outCapCert298 : outCapBox298.Certified :=
  outward_count_tree_sound outCapTree298 outCapPass298

def outCapBox303 : OutwardCountBox := ⟨0,6144,68096,85504,4096,4864⟩
def outCapTree303 : OutwardCountTree := (.splitQ 76800 (.splitA 4480 (.splitP 3072 (.splitQ 72448 (.splitP 1536 (.splitA 4288 .leaf .leaf) (.splitA 4288 .leaf .leaf)) (.splitP 1536 (.splitA 4288 .leaf .leaf) (.splitA 4288 .leaf .leaf))) (.splitP 5376 (.splitP 4800 (.splitQ 72448 (.splitA 4288 .leaf .leaf) (.splitA 4288 .leaf .leaf)) .skip) .skip)) (.splitP 3072 (.splitQ 72448 (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf))) (.splitP 5376 (.splitP 4800 (.splitQ 72448 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) .skip) .skip))) (.splitA 4480 (.splitP 3072 (.splitQ 81152 (.splitA 4288 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 4288 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitP 5376 (.splitQ 81152 (.splitA 4288 .leaf .leaf) (.splitA 4288 .leaf .leaf)) .skip)) (.splitP 3072 (.splitQ 81152 (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) (.splitP 1536 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf))) (.splitP 5376 (.splitQ 81152 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) .skip))))
theorem outCapPass303 : outCapTree303.check outCapBox303=true := by
  decide +kernel
theorem outCapCert303 : outCapBox303.Certified :=
  outward_count_tree_sound outCapTree303 outCapPass303

def outCapBox304 : OutwardCountBox := ⟨0,6144,68096,85504,4864,5632⟩
def outCapTree304 : OutwardCountTree := (.splitQ 76800 (.splitA 5248 (.splitP 3072 (.splitQ 72448 (.splitP 1536 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) (.splitP 1536 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf))) (.splitP 5376 (.splitP 4800 (.splitQ 72448 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) .skip) .skip)) (.splitP 3072 (.splitQ 72448 (.splitP 1536 (.splitA 5440 .leaf .leaf) (.splitQ 70144 .leaf .leaf)) (.splitP 1536 (.splitA 5440 .leaf .leaf) (.splitA 5440 .leaf .leaf))) (.splitP 5376 (.splitP 4800 (.splitQ 72448 (.splitQ 70144 .leaf .leaf) .leaf) .skip) .skip))) (.splitP 3072 (.splitA 5248 (.splitQ 81152 (.splitP 1536 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) (.splitP 1536 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf))) (.splitQ 81152 (.splitP 1536 (.splitA 5440 .leaf .leaf) (.splitA 5440 .leaf .leaf)) (.splitP 1536 (.splitA 5440 .leaf .leaf) .leaf))) (.splitP 5376 (.splitA 5248 (.splitQ 81152 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) (.splitQ 81152 (.splitQ 78848 .leaf .leaf) .leaf)) .skip)))
theorem outCapPass304 : outCapTree304.check outCapBox304=true := by
  decide +kernel
theorem outCapCert304 : outCapBox304.Certified :=
  outward_count_tree_sound outCapTree304 outCapPass304

def outCapBox305 : OutwardCountBox := ⟨6144,8192,68096,85504,4096,5632⟩
def outCapTree305 : OutwardCountTree := .skip
theorem outCapPass305 : outCapTree305.check outCapBox305=true := by
  decide +kernel
theorem outCapCert305 : outCapBox305.Certified :=
  outward_count_tree_sound outCapTree305 outCapPass305

def outCapBox308 : OutwardCountBox := ⟨0,6144,68096,76800,5632,7168⟩
def outCapTree308 : OutwardCountTree := (.splitA 6400 (.splitP 3072 (.splitQ 72448 (.splitA 6016 (.splitP 1536 (.splitQ 70144 .leaf .leaf) (.splitQ 70144 .leaf .leaf)) (.splitP 1536 (.splitQ 70144 .leaf .leaf) (.splitQ 70144 .leaf .leaf))) (.splitA 6016 (.splitP 1536 (.splitQ 74496 .leaf .leaf) (.splitQ 74496 .leaf .leaf)) (.splitP 1536 (.splitQ 74496 .leaf .leaf) .leaf))) (.splitP 5376 (.splitP 4800 (.splitQ 72448 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) .skip) .skip)) (.splitQ 72448 (.splitP 4608 (.splitP 2304 (.splitA 6784 (.splitQ 70144 .leaf .leaf) (.splitQ 70144 .leaf .leaf)) (.splitA 6784 .leaf .leaf)) .skip) (.splitP 3072 (.splitA 6784 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitP 5376 (.splitP 4800 (.splitA 6784 .leaf .leaf) .skip) .skip))))
theorem outCapPass308 : outCapTree308.check outCapBox308=true := by
  decide +kernel
theorem outCapCert308 : outCapBox308.Certified :=
  outward_count_tree_sound outCapTree308 outCapPass308

def outCapBox309 : OutwardCountBox := ⟨0,6144,76800,85504,5632,7168⟩
def outCapTree309 : OutwardCountTree := (.splitA 6400 (.splitP 3072 (.splitQ 81152 (.splitA 6016 (.splitP 1536 (.splitQ 78848 .leaf .leaf) .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 6016 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitP 5376 (.splitQ 81152 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) .skip)) (.splitP 3072 (.splitQ 81152 (.splitA 6784 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 6784 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf))) (.splitP 5376 (.splitQ 81152 (.splitA 6784 .leaf .leaf) (.splitA 6784 .leaf .leaf)) .skip)))
theorem outCapPass309 : outCapTree309.check outCapBox309=true := by
  decide +kernel
theorem outCapCert309 : outCapBox309.Certified :=
  outward_count_tree_sound outCapTree309 outCapPass309

def outCapBox310 : OutwardCountBox := ⟨6144,8192,68096,85504,5632,7168⟩
def outCapTree310 : OutwardCountTree := .skip
theorem outCapPass310 : outCapTree310.check outCapBox310=true := by
  decide +kernel
theorem outCapCert310 : outCapBox310.Certified :=
  outward_count_tree_sound outCapTree310 outCapPass310

def outCapBox313 : OutwardCountBox := ⟨0,8192,68096,85504,7168,9472⟩
def outCapTree313 : OutwardCountTree := (.splitP 6144 (.splitQ 76800 (.splitA 8320 (.splitQ 72448 (.splitP 4608 (.splitA 7744 (.splitP 2304 (.splitQ 70144 .leaf .leaf) .leaf) (.splitP 2304 (.splitQ 70144 .leaf .leaf) .leaf)) .skip) (.splitP 3072 (.splitA 7744 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitP 5376 (.splitP 4800 (.splitA 7744 .leaf .leaf) .skip) .skip))) (.splitQ 72448 (.splitP 4608 (.splitP 2304 (.splitA 8896 .leaf .leaf) (.splitA 8896 .leaf .leaf)) .skip) (.splitP 3072 (.splitA 8896 .leaf .leaf) .leaf))) (.splitA 8320 (.splitP 3072 (.splitQ 81152 (.splitA 7744 (.splitP 1536 .leaf .leaf) (.splitP 1536 .leaf .leaf)) (.splitA 7744 (.splitP 1536 .leaf .leaf) .leaf)) (.splitP 5376 (.splitQ 81152 (.splitA 7744 .leaf .leaf) (.splitA 7744 .leaf .leaf)) .skip)) (.splitP 3072 (.splitQ 81152 (.splitA 8896 .leaf .leaf) (.splitA 8896 .leaf .leaf)) (.splitP 5376 (.splitQ 81152 .leaf .leaf) .skip)))) .skip)
theorem outCapPass313 : outCapTree313.check outCapBox313=true := by
  decide +kernel
theorem outCapCert313 : outCapBox313.Certified :=
  outward_count_tree_sound outCapTree313 outCapPass313

def outCapBox314 : OutwardCountBox := ⟨0,8192,68096,85504,9472,11776⟩
def outCapTree314 : OutwardCountTree := (.splitP 6144 (.splitQ 76800 (.splitA 10624 (.splitQ 72448 (.splitP 4608 (.splitP 2304 (.splitA 10048 .leaf .leaf) .leaf) .skip) (.splitP 3072 (.splitA 10048 .leaf .leaf) .leaf)) (.splitQ 72448 (.splitP 4608 (.splitP 2304 .leaf .leaf) .skip) (.splitP 3072 .leaf .leaf))) (.splitA 10624 (.splitP 3072 (.splitQ 81152 (.splitA 10048 .leaf .leaf) .leaf) (.splitP 5376 (.splitQ 81152 .leaf .leaf) .skip)) (.splitP 3072 (.splitQ 81152 .leaf .leaf) (.splitP 5376 (.splitQ 81152 .leaf .leaf) .skip)))) .skip)
theorem outCapPass314 : outCapTree314.check outCapBox314=true := by
  decide +kernel
theorem outCapCert314 : outCapBox314.Certified :=
  outward_count_tree_sound outCapTree314 outCapPass314

end SharpKL
