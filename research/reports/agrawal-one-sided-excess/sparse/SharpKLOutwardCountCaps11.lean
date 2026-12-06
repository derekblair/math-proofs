import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox278 : OutwardCountBox := ⟨0,1296,16384,18688,14848,16384⟩
def outCapTree278 : OutwardCountTree := (.splitQ 17408 (.splitA 15616 (.splitA 15232 (.splitQ 16896 (.splitA 15040 (.splitQ 16640 .leaf .leaf) (.splitQ 16640 .leaf .leaf)) (.splitQ 17152 (.splitA 15040 .leaf .leaf) .leaf)) (.splitQ 16896 (.splitQ 16640 (.splitA 15424 .leaf .leaf) (.splitP 640 .leaf .leaf)) (.splitQ 17152 .leaf .leaf))) (.splitQ 16896 (.splitA 16000 (.splitQ 16640 (.splitA 15808 .leaf .leaf) (.splitP 640 .leaf .leaf)) (.splitQ 16640 (.splitA 16192 .leaf .leaf) .leaf)) (.splitA 16000 (.splitQ 17152 .leaf .leaf) (.splitQ 17152 .leaf .leaf)))) (.splitA 15616 (.splitQ 17920 (.splitA 15232 (.splitQ 17664 .leaf .leaf) (.splitQ 17664 .leaf .leaf)) (.splitA 15232 (.splitQ 18176 .leaf (.splitQ 18432 .leaf .leaf)) (.splitQ 18176 .leaf .leaf))) (.splitQ 17920 (.splitA 16000 (.splitQ 17664 .leaf .leaf) (.splitQ 17664 .leaf .leaf)) (.splitA 16000 (.splitQ 18176 .leaf .leaf) (.splitQ 18176 .leaf .leaf)))))
theorem outCapPass278 : outCapTree278.check outCapBox278=true := by
  decide +kernel
theorem outCapCert278 : outCapBox278.Certified :=
  outward_count_tree_sound outCapTree278 outCapPass278

def outCapBox279 : OutwardCountBox := ⟨0,1296,18688,20992,13312,16384⟩
def outCapTree279 : OutwardCountTree := (.splitA 14848 (.splitA 14080 (.splitQ 19712 (.splitA 13696 (.splitQ 19200 (.splitA 13504 .leaf .leaf) (.splitA 13504 .leaf .leaf)) (.splitQ 19200 (.splitA 13888 .leaf .leaf) (.splitA 13888 .leaf .leaf))) (.splitA 13696 (.splitQ 20224 .leaf (.splitQ 20480 .leaf .leaf)) (.splitQ 20224 .leaf (.splitQ 20480 .leaf .leaf)))) (.splitQ 19712 (.splitA 14464 (.splitQ 19200 (.splitA 14272 .leaf .leaf) .leaf) (.splitQ 19200 (.splitP 640 .leaf .leaf) .leaf)) (.splitQ 20224 (.splitA 14464 .leaf .leaf) (.splitA 14464 (.splitQ 20480 .leaf .leaf) (.splitQ 20480 .leaf .leaf))))) (.splitQ 19712 (.splitA 15616 (.splitQ 19200 (.splitA 15232 .leaf .leaf) (.splitA 15232 .leaf .leaf)) (.splitQ 19200 (.splitA 16000 .leaf .leaf) (.splitA 16000 .leaf .leaf))) (.splitA 15616 (.splitQ 20224 (.splitA 15232 .leaf .leaf) (.splitA 15232 .leaf .leaf)) (.splitQ 20224 (.splitA 16000 .leaf .leaf) (.splitA 16000 .leaf .leaf)))))
theorem outCapPass279 : outCapTree279.check outCapBox279=true := by
  decide +kernel
theorem outCapCert279 : outCapBox279.Certified :=
  outward_count_tree_sound outCapTree279 outCapPass279

def outCapBox280 : OutwardCountBox := ⟨1296,1728,16384,20992,13312,16384⟩
def outCapTree280 : OutwardCountTree := .skip
theorem outCapPass280 : outCapTree280.check outCapBox280=true := by
  decide +kernel
theorem outCapCert280 : outCapBox280.Certified :=
  outward_count_tree_sound outCapTree280 outCapPass280

def outCapBox281 : OutwardCountBox := ⟨0,1728,20992,25856,13312,16384⟩
def outCapTree281 : OutwardCountTree := (.splitA 14848 (.splitQ 23296 (.splitA 14080 (.splitQ 22016 (.splitA 13696 (.splitQ 21504 .leaf .leaf) (.splitQ 21504 .leaf .leaf)) (.splitA 13696 (.splitQ 22528 .leaf .leaf) (.splitQ 22528 .leaf .leaf))) (.splitQ 22016 (.splitA 14464 (.splitQ 21504 .leaf .leaf) (.splitQ 21504 .leaf .leaf)) (.splitQ 22528 (.splitA 14464 .leaf .leaf) (.splitA 14464 .leaf .leaf)))) (.splitA 14080 (.splitQ 24576 (.splitA 13696 (.splitQ 23808 .leaf .leaf) (.splitQ 23808 .leaf .leaf)) (.splitA 13696 .leaf .leaf)) (.splitQ 24576 (.splitQ 23808 .leaf .leaf) (.splitA 14464 .leaf .leaf)))) (.splitQ 23296 (.splitQ 22016 (.splitA 15616 (.splitA 15232 (.splitQ 21504 .leaf .leaf) (.splitQ 21504 .leaf .leaf)) (.splitQ 21504 .leaf .leaf)) (.splitA 15616 (.splitQ 22528 .leaf (.splitA 15232 .leaf .leaf)) (.splitQ 22528 .leaf .leaf))) (.splitQ 24576 (.splitA 15616 (.splitQ 23808 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf))))
theorem outCapPass281 : outCapTree281.check outCapBox281=true := by
  decide +kernel
theorem outCapCert281 : outCapBox281.Certified :=
  outward_count_tree_sound outCapTree281 outCapPass281

def outCapBox282 : OutwardCountBox := ⟨1728,3456,16384,25856,13312,16384⟩
def outCapTree282 : OutwardCountTree := .skip
theorem outCapPass282 : outCapTree282.check outCapBox282=true := by
  decide +kernel
theorem outCapCert282 : outCapBox282.Certified :=
  outward_count_tree_sound outCapTree282 outCapPass282

def outCapBox283 : OutwardCountBox := ⟨0,3456,25856,35584,13312,16384⟩
def outCapTree283 : OutwardCountTree := (.splitQ 30720 (.splitP 2592 (.splitP 1936 (.splitA 14848 (.splitQ 28160 (.splitA 14080 (.splitQ 26880 .leaf .leaf) (.splitQ 26880 .leaf .leaf)) (.splitA 14080 (.splitQ 29440 .leaf .leaf) (.splitQ 29440 .leaf .leaf))) (.splitQ 28160 (.splitA 15616 (.splitQ 26880 .leaf .leaf) .leaf) (.splitQ 29440 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf)))) .skip) .skip) (.splitP 2592 (.splitA 14848 (.splitQ 33024 (.splitA 14080 (.splitQ 31744 .leaf .leaf) (.splitQ 31744 .leaf .leaf)) (.splitA 14080 (.splitQ 34304 .leaf .leaf) (.splitQ 34304 .leaf .leaf))) (.splitQ 33024 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf))) .skip))
theorem outCapPass283 : outCapTree283.check outCapBox283=true := by
  decide +kernel
theorem outCapCert283 : outCapBox283.Certified :=
  outward_count_tree_sound outCapTree283 outCapPass283

def outCapBox284 : OutwardCountBox := ⟨0,3456,35584,55040,13312,16384⟩
def outCapTree284 : OutwardCountTree := (.splitQ 45312 (.splitQ 40448 (.splitP 2592 (.splitA 14848 (.splitQ 37888 (.splitA 14080 .leaf .leaf) (.splitA 14080 .leaf .leaf)) (.splitQ 37888 .leaf .leaf)) .skip) (.splitA 14848 (.splitQ 42752 (.splitP 2592 (.splitA 14080 .leaf .leaf) .skip) (.splitA 14080 .leaf .leaf)) (.splitQ 42752 .leaf .leaf))) (.splitQ 50176 (.splitA 14848 (.splitQ 47616 (.splitA 14080 .leaf .leaf) .leaf) (.splitQ 47616 .leaf .leaf)) (.splitA 14848 (.splitQ 52480 .leaf .leaf) (.splitQ 52480 .leaf .leaf))))
theorem outCapPass284 : outCapTree284.check outCapBox284=true := by
  decide +kernel
theorem outCapCert284 : outCapBox284.Certified :=
  outward_count_tree_sound outCapTree284 outCapPass284

def outCapBox285 : OutwardCountBox := ⟨3456,4608,16384,55040,4096,16384⟩
def outCapTree285 : OutwardCountTree := .skip
theorem outCapPass285 : outCapTree285.check outCapBox285=true := by
  decide +kernel
theorem outCapCert285 : outCapBox285.Certified :=
  outward_count_tree_sound outCapTree285 outCapPass285

def outCapBox289 : OutwardCountBox := ⟨0,4608,55040,68096,4096,5632⟩
def outCapTree289 : OutwardCountTree := (.splitA 4864 (.splitQ 61440 (.splitA 4480 (.splitP 2304 .leaf (.splitP 4032 .leaf .skip)) (.splitP 2304 (.splitQ 58112 .leaf .leaf) (.splitP 4032 (.splitQ 58112 .leaf .leaf) .skip))) (.splitA 4480 (.splitP 2304 (.splitQ 64768 .leaf .leaf) (.splitQ 64768 .leaf .leaf)) (.splitP 2304 (.splitQ 64768 (.splitA 4672 .leaf .leaf) (.splitA 4672 .leaf .leaf)) (.splitQ 64768 (.splitP 4032 .leaf .skip) (.splitA 4672 .leaf .leaf))))) (.splitQ 61440 (.splitA 5248 (.splitP 2304 (.splitQ 58112 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) (.splitP 4032 (.splitQ 58112 .leaf .leaf) .skip)) (.splitP 2304 (.splitQ 58112 (.splitA 5440 .leaf .leaf) (.splitA 5440 .leaf .leaf)) (.splitP 4032 (.splitQ 58112 .leaf (.splitA 5440 .leaf .leaf)) .skip))) (.splitA 5248 (.splitP 2304 (.splitQ 64768 (.splitA 5056 .leaf .leaf) (.splitA 5056 .leaf .leaf)) (.splitQ 64768 (.splitP 4032 (.splitA 5056 .leaf .leaf) .skip) (.splitA 5056 .leaf .leaf))) (.splitP 2304 (.splitQ 64768 (.splitA 5440 .leaf (.splitP 1152 .leaf .leaf)) (.splitA 5440 .leaf .leaf)) (.splitQ 64768 (.splitP 4032 (.splitA 5440 .leaf .leaf) .skip) (.splitA 5440 .leaf .leaf))))))
theorem outCapPass289 : outCapTree289.check outCapBox289=true := by
  decide +kernel
theorem outCapCert289 : outCapBox289.Certified :=
  outward_count_tree_sound outCapTree289 outCapPass289

def outCapBox291 : OutwardCountBox := ⟨0,4608,55040,68096,5632,6400⟩
def outCapTree291 : OutwardCountTree := (.splitQ 61440 (.splitA 6016 (.splitQ 58112 (.splitP 2304 (.splitA 5824 .leaf .leaf) (.splitP 4032 .leaf .skip)) (.splitP 2304 (.splitA 5824 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitP 4032 (.splitA 5824 .leaf .leaf) .skip))) (.splitQ 58112 (.splitP 2304 (.splitA 6208 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitP 4032 .leaf .skip)) (.splitP 2304 (.splitA 6208 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitP 4032 .leaf .skip)))) (.splitA 6016 (.splitP 2304 (.splitQ 64768 (.splitA 5824 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitA 5824 .leaf .leaf)) (.splitQ 64768 (.splitP 4032 (.splitA 5824 .leaf .leaf) .skip) (.splitA 5824 .leaf .leaf))) (.splitQ 64768 (.splitP 2304 (.splitA 6208 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitP 4032 .leaf .skip)) (.splitP 2304 (.splitP 1152 .leaf .leaf) .leaf))))
theorem outCapPass291 : outCapTree291.check outCapBox291=true := by
  decide +kernel
theorem outCapCert291 : outCapBox291.Certified :=
  outward_count_tree_sound outCapTree291 outCapPass291

def outCapBox292 : OutwardCountBox := ⟨0,4608,55040,68096,6400,7168⟩
def outCapTree292 : OutwardCountTree := (.splitQ 61440 (.splitQ 58112 (.splitA 6784 (.splitP 2304 (.splitP 1152 (.splitQ 56576 .leaf .leaf) .leaf) .leaf) (.splitP 2304 (.splitP 1152 .leaf .leaf) .leaf)) (.splitA 6784 (.splitP 2304 (.splitP 1152 (.splitQ 59648 .leaf .leaf) .leaf) .leaf) (.splitP 2304 (.splitQ 59648 .leaf .leaf) .leaf))) (.splitQ 64768 (.splitP 2304 (.splitA 6784 (.splitP 1152 .leaf .leaf) (.splitQ 62976 .leaf .leaf)) (.splitP 4032 (.splitA 6784 .leaf .leaf) .skip)) (.splitP 2304 (.splitA 6784 (.splitP 1152 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitA 6784 .leaf .leaf))))
theorem outCapPass292 : outCapTree292.check outCapBox292=true := by
  decide +kernel
theorem outCapCert292 : outCapBox292.Certified :=
  outward_count_tree_sound outCapTree292 outCapPass292

def outCapBox294 : OutwardCountBox := ⟨0,4608,55040,68096,7168,8704⟩
def outCapTree294 : OutwardCountTree := (.splitQ 61440 (.splitA 7936 (.splitQ 58112 (.splitP 2304 (.splitA 7552 (.splitQ 56576 .leaf .leaf) (.splitP 1152 .leaf .leaf)) (.splitP 4032 (.splitP 3600 (.splitA 7552 .leaf .leaf) .skip) .skip)) (.splitP 2304 (.splitA 7552 (.splitQ 59648 .leaf .leaf) (.splitQ 59648 .leaf .leaf)) (.splitP 4032 (.splitA 7552 .leaf .leaf) .skip))) (.splitQ 58112 (.splitP 2304 (.splitA 8320 (.splitP 1152 .leaf .leaf) .leaf) (.splitP 4032 .leaf .skip)) (.splitP 2304 (.splitA 8320 .leaf .leaf) .leaf))) (.splitA 7936 (.splitQ 64768 (.splitP 2304 (.splitA 7552 (.splitQ 62976 .leaf .leaf) .leaf) (.splitP 4032 (.splitA 7552 .leaf .leaf) .skip)) (.splitP 2304 (.splitA 7552 .leaf .leaf) (.splitA 7552 .leaf .leaf))) (.splitQ 64768 (.splitP 2304 (.splitA 8320 .leaf .leaf) .leaf) (.splitP 2304 (.splitA 8320 .leaf .leaf) .leaf))))
theorem outCapPass294 : outCapTree294.check outCapBox294=true := by
  decide +kernel
theorem outCapCert294 : outCapBox294.Certified :=
  outward_count_tree_sound outCapTree294 outCapPass294

end SharpKL
