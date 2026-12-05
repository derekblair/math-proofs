import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox79 : OutwardCountBox := ⟨0,768,11904,12544,15088,15728⟩
def outCapTree79 : OutwardCountTree := (.splitQ 12224 (.splitA 15408 (.splitQ 12064 (.splitA 15248 .leaf .leaf) (.splitA 15248 .leaf .leaf)) (.splitQ 12064 (.splitA 15568 (.splitQ 11984 .leaf .leaf) (.splitP 384 (.splitQ 11984 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 384 .leaf .leaf) (.splitP 384 (.splitQ 12144 .leaf .leaf) .leaf)))) (.splitA 15408 (.splitQ 12384 (.splitA 15248 .leaf .leaf) (.splitA 15248 .leaf (.splitP 384 .leaf .leaf))) (.splitQ 12384 (.splitA 15568 (.splitP 384 .leaf .leaf) (.splitP 384 (.splitQ 12304 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 384 (.splitQ 12464 .leaf .leaf) .leaf) (.splitP 384 (.splitQ 12464 .leaf .leaf) .leaf)))))
theorem outCapPass79 : outCapTree79.check outCapBox79=true := by
  decide +kernel
theorem outCapCert79 : outCapBox79.Certified :=
  outward_count_tree_sound outCapTree79 outCapPass79

def outCapBox82 : OutwardCountBox := ⟨0,768,11904,12224,15728,16048⟩
def outCapTree82 : OutwardCountTree := (.splitQ 12064 (.splitA 15888 (.splitP 384 (.splitQ 11984 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitQ 11984 .leaf .leaf)) (.splitP 384 (.splitQ 11984 (.splitA 15968 (.splitQ 11952 .leaf .leaf) (.splitP 192 .leaf .leaf)) (.splitA 15968 (.splitQ 12032 .leaf .leaf) (.splitP 192 .leaf .leaf))) (.splitQ 11984 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)))) (.splitA 15888 (.splitQ 12144 (.splitP 384 (.splitA 15808 .leaf .leaf) .leaf) (.splitP 384 (.splitA 15840 .leaf .leaf) .leaf)) (.splitQ 12144 (.splitP 384 (.splitA 15968 .leaf (.splitP 192 .leaf .leaf)) (.splitA 15968 .leaf .leaf)) (.splitP 384 (.splitA 16000 (.splitP 192 .leaf .leaf) (.splitQ 12192 .leaf .leaf)) (.splitA 16000 .leaf .leaf)))))
theorem outCapPass82 : outCapTree82.check outCapBox82=true := by
  decide +kernel
theorem outCapCert82 : outCapBox82.Certified :=
  outward_count_tree_sound outCapTree82 outCapPass82

def outCapBox85 : OutwardCountBox := ⟨0,768,11904,12064,16048,16208⟩
def outCapTree85 : OutwardCountTree := (.splitP 384 (.splitQ 11984 (.splitA 16128 (.splitP 96 (.splitQ 11936 .leaf .leaf) (.splitA 16096 .leaf .leaf)) (.splitP 96 (.splitA 16176 .leaf .leaf) (.splitP 304 (.splitA 16176 .leaf .leaf) .leaf))) (.splitA 16128 (.splitQ 12032 (.splitP 192 .leaf .leaf) (.splitP 288 .leaf .leaf)) (.splitP 192 (.splitQ 12016 .leaf (.splitA 16176 .leaf .leaf)) (.splitQ 12016 .leaf .leaf)))) (.splitQ 11984 (.splitA 16160 .leaf .leaf) (.splitA 16128 .leaf .leaf)))
theorem outCapPass85 : outCapTree85.check outCapBox85=true := by
  decide +kernel
theorem outCapCert85 : outCapBox85.Certified :=
  outward_count_tree_sound outCapTree85 outCapPass85

def outCapBox87 : OutwardCountBox := ⟨0,384,11904,12064,16208,16384⟩
def outCapTree87 : OutwardCountTree := (.splitQ 11984 (.splitA 16336 (.splitA 16272 (.splitP 192 (.splitQ 11936 .leaf (.splitA 16240 .leaf .leaf)) (.splitQ 11936 .leaf .leaf)) (.splitP 96 (.splitQ 11936 (.splitA 16304 .leaf .leaf) (.splitA 16304 .leaf .leaf)) (.splitQ 11952 (.splitP 160 .leaf (.splitA 16304 .leaf .leaf)) (.splitP 160 .leaf (.splitP 272 .leaf .leaf))))) (.splitQ 11952 (.splitP 96 (.splitQ 11936 (.splitA 16352 .leaf .leaf) .leaf) (.splitP 160 .leaf (.splitA 16352 .leaf .leaf))) (.splitP 96 (.splitA 16352 .leaf .leaf) (.splitP 304 .leaf .leaf)))) (.splitA 16288 (.splitP 96 (.splitQ 12016 (.splitA 16256 .leaf .leaf) (.splitA 16256 .leaf .leaf)) (.splitA 16256 (.splitQ 12016 .leaf .leaf) (.splitQ 12032 .leaf .leaf))) (.splitP 192 (.splitQ 12016 (.splitA 16336 (.splitP 96 .leaf .leaf) (.splitP 48 .leaf (.splitA 16352 .leaf .leaf))) (.splitA 16336 (.splitP 96 .leaf .leaf) (.splitQ 12048 (.splitA 16352 .leaf .leaf) (.splitP 48 .leaf .leaf)))) (.splitQ 12016 (.splitA 16336 .leaf .leaf) (.splitA 16336 .leaf .leaf)))))
theorem outCapPass87 : outCapTree87.check outCapBox87=true := by
  decide +kernel
theorem outCapCert87 : outCapBox87.Certified :=
  outward_count_tree_sound outCapTree87 outCapPass87

def outCapBox88 : OutwardCountBox := ⟨384,768,11904,12064,16208,16384⟩
def outCapTree88 : OutwardCountTree := (.splitQ 11984 (.splitA 16336 (.splitA 16272 (.splitP 576 .leaf .leaf) (.splitP 576 .leaf .leaf)) (.splitQ 11952 .leaf .leaf)) (.splitA 16288 (.splitP 576 .leaf .leaf) (.splitP 480 .leaf (.splitQ 12016 .leaf .leaf))))
theorem outCapPass88 : outCapTree88.check outCapBox88=true := by
  decide +kernel
theorem outCapCert88 : outCapBox88.Certified :=
  outward_count_tree_sound outCapTree88 outCapPass88

def outCapBox90 : OutwardCountBox := ⟨0,768,12064,12224,16048,16208⟩
def outCapTree90 : OutwardCountTree := (.splitP 384 (.splitQ 12144 (.splitA 16128 (.splitP 288 (.splitA 16096 .leaf .leaf) .leaf) (.splitP 192 (.splitQ 12096 .leaf .leaf) .leaf)) (.splitA 16160 (.splitA 16096 (.splitP 96 .leaf .leaf) (.splitP 192 (.splitQ 12176 .leaf .leaf) .leaf)) (.splitQ 12192 (.splitP 192 .leaf .leaf) (.splitP 288 .leaf .leaf)))) (.splitQ 12144 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)))
theorem outCapPass90 : outCapTree90.check outCapBox90=true := by
  decide +kernel
theorem outCapCert90 : outCapBox90.Certified :=
  outward_count_tree_sound outCapTree90 outCapPass90

def outCapBox91 : OutwardCountBox := ⟨0,768,12064,12224,16208,16384⟩
def outCapTree91 : OutwardCountTree := (.splitQ 12144 (.splitP 384 (.splitA 16288 (.splitQ 12112 (.splitP 192 (.splitA 16256 .leaf .leaf) .leaf) (.splitP 96 .leaf (.splitP 304 .leaf .leaf))) (.splitP 192 (.splitQ 12096 (.splitA 16336 .leaf (.splitA 16352 .leaf .leaf)) (.splitA 16336 (.splitQ 12128 .leaf .leaf) (.splitA 16352 .leaf (.splitQ 12112 .leaf .leaf)))) (.splitQ 12096 (.splitA 16336 .leaf .leaf) (.splitA 16336 .leaf .leaf)))) (.splitA 16288 (.splitQ 12112 .leaf .leaf) (.splitP 576 (.splitQ 12096 .leaf .leaf) .leaf))) (.splitP 384 (.splitA 16288 (.splitP 192 (.splitQ 12176 (.splitA 16256 .leaf .leaf) (.splitA 16256 .leaf .leaf)) (.splitQ 12176 .leaf .leaf)) (.splitA 16352 (.splitP 192 (.splitQ 12176 (.splitA 16320 .leaf .leaf) (.splitA 16320 .leaf .leaf)) (.splitQ 12176 .leaf .leaf)) (.splitQ 12192 (.splitP 192 (.splitQ 12160 .leaf .leaf) .leaf) (.splitP 288 (.splitP 144 .leaf .leaf) .leaf)))) (.splitA 16288 (.splitP 576 .leaf .leaf) (.splitQ 12192 (.splitP 576 .leaf .leaf) .leaf))))
theorem outCapPass91 : outCapTree91.check outCapBox91=true := by
  decide +kernel
theorem outCapCert91 : outCapBox91.Certified :=
  outward_count_tree_sound outCapTree91 outCapPass91

def outCapBox93 : OutwardCountBox := ⟨0,768,12224,12544,15728,16048⟩
def outCapTree93 : OutwardCountTree := (.splitQ 12384 (.splitA 15888 (.splitP 384 (.splitQ 12304 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitQ 12304 .leaf .leaf)) (.splitP 384 (.splitQ 12304 (.splitA 15968 (.splitP 192 .leaf .leaf) (.splitP 288 .leaf .leaf)) (.splitA 15968 (.splitP 288 .leaf .leaf) (.splitP 192 .leaf .leaf))) (.splitQ 12304 (.splitA 15968 .leaf .leaf) (.splitA 16000 .leaf .leaf)))) (.splitA 15888 (.splitP 384 (.splitQ 12464 (.splitA 15840 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitQ 12464 .leaf .leaf)) (.splitP 384 (.splitQ 12464 (.splitA 16000 (.splitP 192 .leaf .leaf) (.splitQ 12432 .leaf .leaf)) (.splitA 15968 (.splitQ 12512 .leaf .leaf) (.splitP 192 .leaf .leaf))) (.splitQ 12464 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)))))
theorem outCapPass93 : outCapTree93.check outCapBox93=true := by
  decide +kernel
theorem outCapCert93 : outCapBox93.Certified :=
  outward_count_tree_sound outCapTree93 outCapPass93

def outCapBox96 : OutwardCountBox := ⟨0,768,12224,12384,16048,16208⟩
def outCapTree96 : OutwardCountTree := (.splitP 384 (.splitQ 12304 (.splitA 16128 (.splitP 192 (.splitQ 12256 .leaf .leaf) .leaf) (.splitP 288 (.splitQ 12256 .leaf (.splitA 16176 .leaf .leaf)) .leaf)) (.splitA 16128 (.splitQ 12352 .leaf .leaf) (.splitP 192 (.splitQ 12336 .leaf .leaf) .leaf))) (.splitQ 12304 (.splitA 16128 .leaf .leaf) (.splitA 16160 .leaf .leaf)))
theorem outCapPass96 : outCapTree96.check outCapBox96=true := by
  decide +kernel
theorem outCapCert96 : outCapBox96.Certified :=
  outward_count_tree_sound outCapTree96 outCapPass96

def outCapBox97 : OutwardCountBox := ⟨0,768,12224,12384,16208,16384⟩
def outCapTree97 : OutwardCountTree := (.splitP 384 (.splitQ 12304 (.splitA 16288 (.splitP 192 (.splitQ 12256 .leaf (.splitA 16256 .leaf .leaf)) (.splitQ 12256 .leaf .leaf)) (.splitP 192 (.splitQ 12256 (.splitA 16336 .leaf (.splitP 96 .leaf .leaf)) (.splitA 16336 (.splitP 144 .leaf .leaf) (.splitP 96 .leaf .leaf))) (.splitQ 12256 .leaf (.splitA 16336 .leaf .leaf)))) (.splitA 16288 (.splitQ 12352 (.splitP 192 (.splitA 16256 .leaf .leaf) .leaf) (.splitP 288 (.splitA 16256 .leaf .leaf) .leaf)) (.splitA 16336 (.splitP 192 (.splitQ 12336 .leaf (.splitP 48 .leaf .leaf)) .leaf) (.splitP 192 (.splitQ 12336 .leaf (.splitQ 12352 .leaf .leaf)) .leaf)))) (.splitQ 12304 (.splitA 16288 (.splitP 576 .leaf .leaf) (.splitP 576 (.splitQ 12256 .leaf .leaf) .leaf)) (.splitA 16288 (.splitP 480 .leaf .leaf) (.splitA 16352 .leaf .leaf))))
theorem outCapPass97 : outCapTree97.check outCapBox97=true := by
  decide +kernel
theorem outCapCert97 : outCapBox97.Certified :=
  outward_count_tree_sound outCapTree97 outCapPass97

def outCapBox98 : OutwardCountBox := ⟨0,768,12384,12544,16048,16384⟩
def outCapTree98 : OutwardCountTree := (.splitA 16208 (.splitP 384 (.splitQ 12464 (.splitA 16160 (.splitP 192 (.splitA 16096 .leaf .leaf) .leaf) (.splitQ 12432 .leaf .leaf)) (.splitA 16128 (.splitQ 12512 .leaf .leaf) (.splitP 192 (.splitQ 12496 .leaf .leaf) .leaf))) (.splitQ 12464 (.splitA 16128 .leaf .leaf) (.splitA 16160 .leaf .leaf))) (.splitP 384 (.splitQ 12464 (.splitA 16288 (.splitP 192 (.splitQ 12416 .leaf (.splitA 16256 .leaf .leaf)) .leaf) (.splitP 96 (.splitA 16336 (.splitQ 12416 .leaf .leaf) (.splitQ 12416 .leaf .leaf)) (.splitA 16336 (.splitQ 12432 .leaf .leaf) (.splitQ 12416 .leaf .leaf)))) (.splitA 16288 (.splitQ 12512 (.splitP 192 .leaf .leaf) (.splitP 288 .leaf .leaf)) (.splitA 16336 (.splitP 96 .leaf (.splitQ 12496 .leaf .leaf)) (.splitP 192 (.splitQ 12496 .leaf .leaf) .leaf)))) (.splitQ 12464 (.splitA 16288 (.splitP 576 .leaf .leaf) (.splitP 576 .leaf .leaf)) (.splitA 16288 .leaf (.splitP 480 .leaf .leaf)))))
theorem outCapPass98 : outCapTree98.check outCapBox98=true := by
  decide +kernel
theorem outCapCert98 : outCapBox98.Certified :=
  outward_count_tree_sound outCapTree98 outCapPass98

def outCapBox99 : OutwardCountBox := ⟨768,1024,11264,12544,15088,16384⟩
def outCapTree99 : OutwardCountTree := .skip
theorem outCapPass99 : outCapTree99.check outCapBox99=true := by
  decide +kernel
theorem outCapCert99 : outCapBox99.Certified :=
  outward_count_tree_sound outCapTree99 outCapPass99

end SharpKL
