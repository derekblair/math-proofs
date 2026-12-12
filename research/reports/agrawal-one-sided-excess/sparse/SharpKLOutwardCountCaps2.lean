import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox58 : OutwardCountBox := ⟨0,384,11456,11504,16288,16384⟩
def outCapTree58 : OutwardCountTree := (.splitA 16336 (.splitP 192 (.splitA 16304 (.splitQ 11472 .leaf .leaf) (.splitQ 11472 .leaf (.splitA 16320 (.splitP 144 (.splitP 96 .leaf .leaf) .leaf) (.splitP 144 (.splitA 16328 .leaf .leaf) .leaf)))) (.splitQ 11488 .leaf .leaf)) (.splitP 96 (.splitA 16352 (.splitQ 11488 .leaf .leaf) (.splitQ 11472 (.splitA 16368 .leaf (.splitP 64 (.splitP 32 (.splitP 16 (.splitQ 11464 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitA 16368 (.splitP 64 (.splitQ 11488 .leaf .leaf) .leaf) (.splitP 64 (.splitQ 11488 .leaf .leaf) .leaf)))) (.splitP 160 (.splitQ 11472 .leaf .leaf) (.splitA 16352 (.splitP 208 .leaf .leaf) (.splitQ 11472 .leaf (.splitP 320 .leaf .leaf))))))
theorem outCapPass58 : outCapTree58.check outCapBox58=true := by
  decide +kernel
theorem outCapCert58 : outCapBox58.Certified :=
  outward_count_tree_sound outCapTree58 outCapPass58

def outCapBox59 : OutwardCountBox := ⟨384,768,11424,11504,16288,16384⟩
def outCapTree59 : OutwardCountTree := (.splitP 672 (.splitA 16336 (.splitQ 11456 .leaf .leaf) (.splitQ 11472 .leaf .leaf)) .leaf)
theorem outCapPass59 : outCapTree59.check outCapBox59=true := by
  decide +kernel
theorem outCapCert59 : outCapBox59.Certified :=
  outward_count_tree_sound outCapTree59 outCapPass59

def outCapBox61 : OutwardCountBox := ⟨0,384,11504,11584,16288,16384⟩
def outCapTree61 : OutwardCountTree := (.splitP 192 (.splitA 16336 (.splitQ 11536 (.splitA 16320 (.splitP 144 (.splitA 16304 .leaf .leaf) .leaf) .leaf) (.splitQ 11552 (.splitA 16320 .leaf .leaf) (.splitA 16320 (.splitP 144 (.splitQ 11568 .leaf .leaf) .leaf) (.splitP 144 .leaf .leaf)))) (.splitQ 11552 (.splitA 16352 (.splitQ 11520 (.splitP 48 .leaf .leaf) (.splitP 144 (.splitQ 11536 .leaf .leaf) .leaf)) (.splitQ 11520 (.splitP 144 (.splitA 16368 (.splitP 32 .leaf .leaf) (.splitP 96 (.splitP 16 .leaf .leaf) .leaf)) .leaf) (.splitP 144 (.splitA 16368 (.splitQ 11536 .leaf .leaf) (.splitP 96 (.splitQ 11536 .leaf .leaf) .leaf)) .leaf))) (.splitA 16352 (.splitP 144 (.splitP 96 (.splitQ 11568 .leaf .leaf) .leaf) .leaf) (.splitP 144 (.splitA 16368 (.splitP 96 (.splitQ 11568 .leaf .leaf) .leaf) (.splitP 96 (.splitQ 11568 (.splitP 48 .leaf .leaf) .leaf) .leaf)) .leaf)))) (.splitQ 11536 (.splitA 16336 .leaf .leaf) (.splitA 16336 (.splitQ 11568 .leaf .leaf) (.splitQ 11552 .leaf .leaf))))
theorem outCapPass61 : outCapTree61.check outCapBox61=true := by
  decide +kernel
theorem outCapCert61 : outCapBox61.Certified :=
  outward_count_tree_sound outCapTree61 outCapPass61

def outCapBox62 : OutwardCountBox := ⟨384,768,11504,11584,16288,16384⟩
def outCapTree62 : OutwardCountTree := (.splitP 672 (.splitA 16336 (.splitQ 11536 .leaf .leaf) (.splitQ 11552 .leaf .leaf)) .leaf)
theorem outCapPass62 : outCapTree62.check outCapBox62=true := by
  decide +kernel
theorem outCapCert62 : outCapBox62.Certified :=
  outward_count_tree_sound outCapTree62 outCapPass62

def outCapBox64 : OutwardCountBox := ⟨0,768,11584,11904,15728,16048⟩
def outCapTree64 : OutwardCountTree := (.splitQ 11744 (.splitA 15888 (.splitP 384 (.splitQ 11664 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitQ 11664 .leaf .leaf)) (.splitQ 11664 (.splitP 192 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf (.splitP 480 .leaf .leaf))) (.splitP 192 (.splitA 15968 .leaf (.splitQ 11704 .leaf .leaf)) (.splitA 15968 .leaf (.splitP 480 .leaf .leaf))))) (.splitA 15888 (.splitP 384 (.splitQ 11824 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitQ 11824 .leaf .leaf)) (.splitQ 11824 (.splitP 192 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf (.splitP 480 .leaf .leaf))) (.splitP 384 (.splitA 15968 .leaf (.splitP 288 .leaf .leaf)) (.splitA 16000 .leaf .leaf)))))
theorem outCapPass64 : outCapTree64.check outCapBox64=true := by
  decide +kernel
theorem outCapCert64 : outCapBox64.Certified :=
  outward_count_tree_sound outCapTree64 outCapPass64

def outCapBox67 : OutwardCountBox := ⟨0,768,11584,11744,16048,16288⟩
def outCapTree67 : OutwardCountTree := (.splitA 16160 (.splitP 384 (.splitQ 11664 (.splitP 192 (.splitA 16096 .leaf (.splitQ 11632 .leaf .leaf)) (.splitA 16096 .leaf .leaf)) (.splitP 192 (.splitA 16096 .leaf (.splitQ 11712 .leaf .leaf)) (.splitA 16096 .leaf .leaf))) (.splitQ 11664 (.splitP 672 .leaf .leaf) (.splitP 672 .leaf .leaf))) (.splitQ 11664 (.splitP 192 (.splitA 16224 (.splitQ 11616 (.splitA 16192 .leaf .leaf) (.splitP 96 .leaf .leaf)) (.splitQ 11616 (.splitA 16256 .leaf .leaf) (.splitQ 11648 (.splitA 16256 .leaf .leaf) (.splitA 16256 .leaf .leaf)))) (.splitA 16224 (.splitP 336 .leaf (.splitP 544 .leaf .leaf)) (.splitP 480 (.splitQ 11616 .leaf (.splitP 256 .leaf .leaf)) .leaf))) (.splitP 192 (.splitA 16224 (.splitQ 11696 .leaf (.splitP 96 .leaf .leaf)) (.splitQ 11696 (.splitA 16256 .leaf .leaf) (.splitQ 11728 (.splitA 16256 .leaf .leaf) (.splitA 16256 .leaf .leaf)))) (.splitA 16224 (.splitP 336 .leaf (.splitP 544 .leaf .leaf)) (.splitP 480 (.splitQ 11696 .leaf (.splitP 256 .leaf .leaf)) .leaf)))))
theorem outCapPass67 : outCapTree67.check outCapBox67=true := by
  decide +kernel
theorem outCapCert67 : outCapBox67.Certified :=
  outward_count_tree_sound outCapTree67 outCapPass67

def outCapBox70 : OutwardCountBox := ⟨0,384,11584,11664,16288,16384⟩
def outCapTree70 : OutwardCountTree := (.splitP 192 (.splitA 16336 (.splitQ 11616 (.splitA 16320 (.splitP 144 (.splitA 16304 .leaf .leaf) .leaf) .leaf) (.splitQ 11632 (.splitP 48 .leaf .leaf) (.splitA 16320 (.splitP 144 (.splitQ 11648 .leaf .leaf) .leaf) .leaf))) (.splitQ 11632 (.splitA 16352 (.splitQ 11600 (.splitP 48 .leaf .leaf) (.splitP 144 (.splitP 32 .leaf .leaf) .leaf)) (.splitQ 11600 (.splitP 48 .leaf .leaf) (.splitP 144 (.splitQ 11616 .leaf (.splitA 16368 .leaf .leaf)) .leaf))) (.splitA 16352 (.splitP 144 (.splitP 96 (.splitQ 11648 .leaf .leaf) .leaf) .leaf) (.splitP 144 (.splitA 16368 (.splitP 96 .leaf .leaf) (.splitP 96 (.splitQ 11648 .leaf .leaf) .leaf)) .leaf)))) (.splitQ 11616 (.splitA 16336 .leaf .leaf) (.splitA 16336 .leaf (.splitQ 11632 .leaf .leaf))))
theorem outCapPass70 : outCapTree70.check outCapBox70=true := by
  decide +kernel
theorem outCapCert70 : outCapBox70.Certified :=
  outward_count_tree_sound outCapTree70 outCapPass70

def outCapBox71 : OutwardCountBox := ⟨0,384,11664,11744,16288,16384⟩
def outCapTree71 : OutwardCountTree := (.splitP 192 (.splitA 16336 (.splitQ 11696 (.splitA 16320 (.splitA 16304 .leaf .leaf) .leaf) (.splitQ 11712 (.splitP 48 .leaf .leaf) (.splitA 16320 (.splitP 144 (.splitQ 11728 .leaf .leaf) .leaf) .leaf))) (.splitQ 11712 (.splitA 16352 (.splitQ 11696 (.splitP 96 .leaf .leaf) .leaf) (.splitQ 11680 (.splitP 48 .leaf .leaf) (.splitP 144 (.splitQ 11696 .leaf (.splitA 16368 .leaf .leaf)) .leaf))) (.splitA 16352 .leaf (.splitP 144 (.splitA 16368 .leaf (.splitP 96 (.splitQ 11728 .leaf .leaf) .leaf)) .leaf)))) (.splitQ 11696 (.splitA 16336 .leaf .leaf) (.splitA 16336 .leaf (.splitQ 11712 .leaf .leaf))))
theorem outCapPass71 : outCapTree71.check outCapBox71=true := by
  decide +kernel
theorem outCapCert71 : outCapBox71.Certified :=
  outward_count_tree_sound outCapTree71 outCapPass71

def outCapBox72 : OutwardCountBox := ⟨384,768,11584,11744,16288,16384⟩
def outCapTree72 : OutwardCountTree := (.splitQ 11664 (.splitP 672 (.splitA 16336 (.splitQ 11616 .leaf .leaf) (.splitQ 11632 .leaf .leaf)) .leaf) (.splitA 16336 (.splitQ 11712 .leaf .leaf) (.splitP 576 .leaf .leaf)))
theorem outCapPass72 : outCapTree72.check outCapBox72=true := by
  decide +kernel
theorem outCapCert72 : outCapBox72.Certified :=
  outward_count_tree_sound outCapTree72 outCapPass72

def outCapBox74 : OutwardCountBox := ⟨0,768,11744,11904,16048,16208⟩
def outCapTree74 : OutwardCountTree := (.splitQ 11824 (.splitP 192 (.splitA 16160 (.splitA 16096 .leaf (.splitQ 11792 .leaf .leaf)) (.splitQ 11792 .leaf .leaf)) (.splitA 16128 (.splitP 336 .leaf .leaf) (.splitP 336 .leaf (.splitP 544 .leaf .leaf)))) (.splitP 192 (.splitA 16128 (.splitA 16096 .leaf .leaf) (.splitQ 11856 (.splitA 16176 .leaf .leaf) (.splitA 16176 .leaf .leaf))) (.splitA 16128 (.splitP 336 .leaf .leaf) (.splitP 336 .leaf (.splitP 544 .leaf .leaf)))))
theorem outCapPass74 : outCapTree74.check outCapBox74=true := by
  decide +kernel
theorem outCapCert74 : outCapBox74.Certified :=
  outward_count_tree_sound outCapTree74 outCapPass74

def outCapBox76 : OutwardCountBox := ⟨0,768,11744,11824,16208,16384⟩
def outCapTree76 : OutwardCountTree := (.splitP 384 (.splitA 16288 (.splitP 288 (.splitA 16256 (.splitQ 11776 .leaf (.splitP 64 .leaf .leaf)) (.splitQ 11792 (.splitP 64 .leaf .leaf) (.splitP 144 .leaf .leaf))) (.splitQ 11776 .leaf .leaf)) (.splitA 16336 (.splitP 192 (.splitQ 11776 (.splitA 16320 .leaf .leaf) (.splitQ 11792 (.splitP 48 .leaf .leaf) (.splitA 16320 .leaf .leaf))) (.splitQ 11776 .leaf .leaf)) (.splitP 96 (.splitQ 11776 (.splitA 16352 .leaf (.splitA 16368 .leaf .leaf)) (.splitA 16352 (.splitQ 11808 .leaf .leaf) (.splitQ 11792 .leaf (.splitA 16368 .leaf .leaf)))) (.splitQ 11792 (.splitP 160 (.splitQ 11760 .leaf .leaf) (.splitP 208 .leaf .leaf)) (.splitP 160 .leaf .leaf))))) (.splitA 16288 (.splitQ 11792 .leaf .leaf) (.splitA 16336 (.splitP 672 .leaf .leaf) (.splitP 576 .leaf .leaf))))
theorem outCapPass76 : outCapTree76.check outCapBox76=true := by
  decide +kernel
theorem outCapCert76 : outCapBox76.Certified :=
  outward_count_tree_sound outCapTree76 outCapPass76

def outCapBox77 : OutwardCountBox := ⟨0,768,11824,11904,16208,16384⟩
def outCapTree77 : OutwardCountTree := (.splitP 192 (.splitA 16336 (.splitA 16272 (.splitQ 11856 (.splitA 16240 .leaf .leaf) (.splitQ 11888 .leaf .leaf)) (.splitQ 11872 (.splitA 16304 (.splitQ 11856 .leaf .leaf) (.splitQ 11840 .leaf (.splitA 16320 .leaf .leaf))) (.splitA 16304 .leaf .leaf))) (.splitQ 11872 (.splitA 16352 (.splitQ 11840 .leaf .leaf) (.splitQ 11840 .leaf (.splitP 144 (.splitA 16368 .leaf .leaf) .leaf))) (.splitP 144 (.splitA 16352 .leaf .leaf) .leaf))) (.splitA 16288 (.splitP 336 (.splitQ 11856 .leaf .leaf) (.splitP 656 (.splitQ 11856 .leaf .leaf) .leaf)) (.splitP 336 (.splitQ 11856 (.splitA 16336 .leaf .leaf) (.splitA 16336 .leaf .leaf)) (.splitP 544 (.splitQ 11856 .leaf (.splitA 16336 .leaf .leaf)) .leaf))))
theorem outCapPass77 : outCapTree77.check outCapBox77=true := by
  decide +kernel
theorem outCapCert77 : outCapBox77.Certified :=
  outward_count_tree_sound outCapTree77 outCapPass77

end SharpKL
