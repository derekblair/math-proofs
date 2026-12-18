import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox102 : OutwardCountBox := ⟨0,1024,12544,13184,15088,15728⟩
def outCapTree102 : OutwardCountTree := (.splitQ 12864 (.splitA 15408 (.splitQ 12704 (.splitA 15248 .leaf (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 12704 (.splitA 15568 (.splitP 256 .leaf (.splitP 832 (.splitQ 12624 .leaf .leaf) .skip)) (.splitP 256 (.splitQ 12624 .leaf .leaf) (.splitP 832 (.splitQ 12624 .leaf .leaf) .skip))) (.splitA 15568 (.splitP 256 .leaf (.splitP 832 (.splitQ 12784 .leaf .leaf) .skip)) (.splitP 256 (.splitQ 12784 .leaf .leaf) (.splitP 832 (.splitQ 12784 .leaf .leaf) .skip))))) (.splitA 15408 (.splitQ 13024 (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 256 .leaf .leaf))) (.splitQ 13024 (.splitA 15568 (.splitP 256 .leaf (.splitP 832 (.splitQ 12944 .leaf .leaf) .skip)) (.splitP 512 (.splitQ 12944 (.splitA 15648 .leaf .leaf) (.splitA 15648 .leaf .leaf)) .leaf)) (.splitA 15568 (.splitP 512 (.splitQ 13104 .leaf .leaf) .leaf) (.splitP 512 (.splitA 15648 (.splitQ 13104 .leaf .leaf) (.splitQ 13104 .leaf .leaf)) .leaf)))))
theorem outCapPass102 : outCapTree102.check outCapBox102=true := by
  decide +kernel
theorem outCapCert102 : outCapBox102.Certified :=
  outward_count_tree_sound outCapTree102 outCapPass102

def outCapBox105 : OutwardCountBox := ⟨0,1024,12544,12864,15728,16048⟩
def outCapTree105 : OutwardCountTree := (.splitQ 12704 (.splitA 15888 (.splitP 256 (.splitQ 12624 (.splitA 15840 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitP 832 (.splitQ 12624 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) .skip)) (.splitP 256 (.splitQ 12624 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)) (.splitP 832 (.splitQ 12624 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)) .skip))) (.splitA 15888 (.splitP 512 (.splitQ 12784 (.splitA 15808 .leaf .leaf) (.splitP 256 .leaf .leaf)) (.splitP 896 (.splitP 800 .leaf .skip) .skip)) (.splitP 512 (.splitQ 12784 (.splitA 15968 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf)) (.splitA 15968 (.splitP 256 .leaf .leaf) (.splitP 128 .leaf .leaf))) (.splitP 896 (.splitP 800 (.splitA 15968 .leaf .leaf) .skip) .skip))))
theorem outCapPass105 : outCapTree105.check outCapBox105=true := by
  decide +kernel
theorem outCapCert105 : outCapBox105.Certified :=
  outward_count_tree_sound outCapTree105 outCapPass105

def outCapBox107 : OutwardCountBox := ⟨0,1024,12544,12704,16048,16384⟩
def outCapTree107 : OutwardCountTree := (.splitA 16208 (.splitP 512 (.splitQ 12624 (.splitA 16128 (.splitP 256 (.splitQ 12576 .leaf .leaf) .leaf) (.splitP 256 (.splitQ 12576 .leaf .leaf) .leaf)) (.splitA 16128 (.splitP 256 (.splitQ 12656 .leaf .leaf) .leaf) (.splitP 128 (.splitQ 12672 .leaf .leaf) (.splitP 224 .leaf .leaf)))) (.splitP 896 (.splitP 800 (.splitQ 12624 .leaf .leaf) .skip) .skip)) (.splitP 512 (.splitQ 12624 (.splitA 16336 (.splitP 128 (.splitA 16272 (.splitQ 12592 .leaf .leaf) (.splitQ 12576 .leaf .leaf)) (.splitA 16272 (.splitP 416 .leaf .leaf) (.splitP 320 .leaf .leaf))) (.splitP 256 (.splitQ 12576 .leaf .leaf) .leaf)) (.splitA 16288 (.splitP 256 (.splitQ 12656 .leaf .leaf) .leaf) (.splitP 128 (.splitA 16336 (.splitQ 12672 .leaf .leaf) (.splitQ 12656 .leaf .leaf)) (.splitA 16336 (.splitP 224 .leaf .leaf) (.splitP 320 .leaf .leaf))))) (.splitP 896 (.splitP 800 (.splitA 16288 (.splitQ 12624 .leaf .leaf) (.splitQ 12624 .leaf .leaf)) .skip) .skip)))
theorem outCapPass107 : outCapTree107.check outCapBox107=true := by
  decide +kernel
theorem outCapCert107 : outCapBox107.Certified :=
  outward_count_tree_sound outCapTree107 outCapPass107

def outCapBox108 : OutwardCountBox := ⟨0,1024,12704,12864,16048,16384⟩
def outCapTree108 : OutwardCountTree := (.splitA 16208 (.splitP 512 (.splitA 16128 (.splitQ 12784 (.splitP 128 .leaf .leaf) (.splitP 256 .leaf .leaf)) (.splitQ 12784 (.splitP 256 (.splitQ 12736 .leaf .leaf) .leaf) (.splitP 128 .leaf .leaf))) (.splitP 896 (.splitP 800 (.splitA 16128 .leaf .leaf) .skip) .skip)) (.splitP 256 (.splitQ 12784 (.splitA 16288 (.splitQ 12752 .leaf .leaf) (.splitA 16336 (.splitQ 12736 .leaf .leaf) (.splitQ 12736 .leaf .leaf))) (.splitA 16288 (.splitQ 12816 .leaf .leaf) (.splitA 16336 (.splitQ 12832 .leaf .leaf) (.splitQ 12816 .leaf .leaf)))) (.splitP 832 (.splitQ 12784 (.splitA 16288 (.splitP 544 .leaf .leaf) (.splitP 544 (.splitQ 12736 .leaf .leaf) .leaf)) (.splitA 16288 (.splitP 544 .leaf .leaf) (.splitP 544 (.splitQ 12816 .leaf .leaf) .leaf))) .skip)))
theorem outCapPass108 : outCapTree108.check outCapBox108=true := by
  decide +kernel
theorem outCapCert108 : outCapBox108.Certified :=
  outward_count_tree_sound outCapTree108 outCapPass108

def outCapBox110 : OutwardCountBox := ⟨0,1024,12864,13184,15728,16048⟩
def outCapTree110 : OutwardCountTree := (.splitQ 13024 (.splitA 15888 (.splitP 512 (.splitA 15808 (.splitQ 12944 .leaf .leaf) (.splitQ 12944 .leaf .leaf)) (.splitP 896 .leaf .skip)) (.splitP 256 (.splitQ 12944 (.splitA 15968 .leaf .leaf) (.splitA 16000 .leaf .leaf)) (.splitP 832 (.splitQ 12944 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)) .skip))) (.splitA 15888 (.splitP 512 (.splitQ 13104 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) (.splitP 896 (.splitP 800 .leaf .skip) .skip)) (.splitP 512 (.splitQ 13104 (.splitA 15968 (.splitP 256 .leaf .leaf) (.splitP 128 .leaf .leaf)) (.splitA 15968 .leaf (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitP 800 (.splitQ 13104 .leaf .leaf) .skip) .skip))))
theorem outCapPass110 : outCapTree110.check outCapBox110=true := by
  decide +kernel
theorem outCapCert110 : outCapBox110.Certified :=
  outward_count_tree_sound outCapTree110 outCapPass110

def outCapBox111 : OutwardCountBox := ⟨0,1024,12864,13184,16048,16384⟩
def outCapTree111 : OutwardCountTree := (.splitQ 13024 (.splitA 16208 (.splitP 512 (.splitQ 12944 (.splitP 256 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)) (.splitA 16128 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitP 800 (.splitQ 12944 .leaf .leaf) .skip) .skip)) (.splitP 512 (.splitA 16288 (.splitQ 12944 (.splitP 256 (.splitQ 12896 .leaf .leaf) .leaf) (.splitP 256 (.splitA 16256 .leaf .leaf) .leaf)) (.splitQ 12944 (.splitP 256 (.splitA 16336 .leaf (.splitQ 12912 .leaf .leaf)) .leaf) (.splitP 128 (.splitA 16352 .leaf .leaf) (.splitP 224 .leaf .leaf)))) (.splitP 896 (.splitP 800 (.splitA 16288 .leaf (.splitQ 12944 .leaf .leaf)) .skip) .skip))) (.splitA 16208 (.splitP 256 (.splitQ 13104 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)) (.splitP 832 (.splitQ 13104 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)) .skip)) (.splitP 512 (.splitQ 13104 (.splitA 16288 (.splitP 256 (.splitQ 13064 .leaf .leaf) .leaf) (.splitP 256 (.splitA 16336 .leaf .leaf) .leaf)) (.splitA 16288 (.splitP 256 .leaf .leaf) (.splitP 256 (.splitA 16336 .leaf .leaf) .leaf))) (.splitP 896 (.splitP 800 (.splitQ 13104 .leaf .leaf) .skip) .skip))))
theorem outCapPass111 : outCapTree111.check outCapBox111=true := by
  decide +kernel
theorem outCapCert111 : outCapBox111.Certified :=
  outward_count_tree_sound outCapTree111 outCapPass111

def outCapBox113 : OutwardCountBox := ⟨0,1024,13184,13824,15088,15728⟩
def outCapTree113 : OutwardCountTree := (.splitQ 13504 (.splitA 15408 (.splitQ 13344 (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 (.splitQ 13424 .leaf .leaf) .leaf))) (.splitQ 13344 (.splitA 15568 (.splitP 512 (.splitA 15488 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 13264 (.splitA 15648 .leaf .leaf) (.splitA 15648 .leaf .leaf)) .leaf)) (.splitA 15568 (.splitP 512 (.splitQ 13424 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 13424 (.splitA 15648 .leaf .leaf) (.splitA 15648 .leaf .leaf)) .leaf)))) (.splitA 15408 (.splitQ 13664 (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 13664 (.splitA 15568 (.splitP 512 (.splitQ 13584 .leaf .leaf) .leaf) (.splitP 512 (.splitA 15648 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 512 (.splitP 256 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 13744 .leaf .leaf) .leaf)))))
theorem outCapPass113 : outCapTree113.check outCapBox113=true := by
  decide +kernel
theorem outCapCert113 : outCapBox113.Certified :=
  outward_count_tree_sound outCapTree113 outCapPass113

def outCapBox116 : OutwardCountBox := ⟨0,1024,13184,13504,15728,16048⟩
def outCapTree116 : OutwardCountTree := (.splitQ 13344 (.splitA 15888 (.splitP 512 (.splitA 15808 (.splitQ 13264 .leaf .leaf) (.splitP 256 .leaf .leaf)) .leaf) (.splitP 512 (.splitQ 13264 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitQ 13264 .leaf .leaf) .skip))) (.splitA 15888 (.splitP 512 (.splitQ 13424 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) .leaf) (.splitP 512 (.splitQ 13424 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf .leaf)) (.splitP 896 .leaf .skip))))
theorem outCapPass116 : outCapTree116.check outCapBox116=true := by
  decide +kernel
theorem outCapCert116 : outCapBox116.Certified :=
  outward_count_tree_sound outCapTree116 outCapPass116

def outCapBox117 : OutwardCountBox := ⟨0,1024,13184,13504,16048,16384⟩
def outCapTree117 : OutwardCountTree := (.splitQ 13344 (.splitA 16208 (.splitP 512 (.splitQ 13264 (.splitA 16128 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf)) (.splitA 16128 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitQ 13264 .leaf .leaf) .skip)) (.splitP 256 (.splitQ 13264 (.splitA 16288 .leaf (.splitQ 13232 .leaf .leaf)) (.splitA 16288 .leaf (.splitA 16336 .leaf .leaf))) (.splitP 832 (.splitQ 13264 (.splitA 16288 (.splitP 544 .leaf .leaf) (.splitP 544 .leaf .leaf)) (.splitA 16288 .leaf (.splitP 544 .leaf .leaf))) .skip))) (.splitA 16208 (.splitP 512 (.splitQ 13424 (.splitA 16128 .leaf (.splitP 256 .leaf .leaf)) (.splitA 16128 .leaf (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitQ 13424 .leaf .leaf) .skip)) (.splitP 256 (.splitQ 13424 (.splitA 16288 .leaf .leaf) (.splitA 16288 .leaf .leaf)) (.splitP 832 (.splitP 544 (.splitQ 13424 (.splitA 16288 .leaf .leaf) .leaf) (.splitQ 13424 .leaf .leaf)) .skip))))
theorem outCapPass117 : outCapTree117.check outCapBox117=true := by
  decide +kernel
theorem outCapCert117 : outCapBox117.Certified :=
  outward_count_tree_sound outCapTree117 outCapPass117

def outCapBox118 : OutwardCountBox := ⟨0,1024,13504,13824,15728,16384⟩
def outCapTree118 : OutwardCountTree := (.splitA 16048 (.splitQ 13664 (.splitA 15888 (.splitP 512 (.splitQ 13584 (.splitA 15808 .leaf .leaf) (.splitA 15808 .leaf .leaf)) .leaf) (.splitP 256 (.splitA 15968 .leaf .leaf) (.splitP 832 (.splitQ 13584 (.splitP 400 .leaf .leaf) .leaf) .skip))) (.splitA 15888 (.splitP 512 (.splitQ 13744 (.splitA 15808 .leaf .leaf) .leaf) .leaf) (.splitP 512 (.splitP 256 (.splitQ 13744 .leaf .leaf) .leaf) .leaf))) (.splitQ 13664 (.splitA 16208 (.splitP 512 (.splitQ 13584 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)) (.splitP 896 (.splitA 16128 .leaf .leaf) .skip)) (.splitP 512 (.splitA 16288 (.splitQ 13584 (.splitP 256 .leaf .leaf) .leaf) (.splitQ 13584 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf))) (.splitP 896 (.splitQ 13584 .leaf .leaf) .skip))) (.splitA 16208 (.splitP 512 (.splitQ 13744 (.splitA 16128 .leaf .leaf) (.splitA 16128 .leaf .leaf)) .leaf) (.splitP 512 (.splitQ 13744 (.splitA 16288 .leaf (.splitP 256 .leaf .leaf)) (.splitA 16288 .leaf .leaf)) (.splitP 896 (.splitA 16288 .leaf .leaf) .skip)))))
theorem outCapPass118 : outCapTree118.check outCapBox118=true := by
  decide +kernel
theorem outCapCert118 : outCapBox118.Certified :=
  outward_count_tree_sound outCapTree118 outCapPass118

def outCapBox122 : OutwardCountBox := ⟨0,1024,13824,14464,15088,15728⟩
def outCapTree122 : OutwardCountTree := (.splitQ 14144 (.splitA 15408 (.splitA 15248 (.splitQ 13984 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitQ 13984 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 13984 (.splitA 15568 (.splitP 512 (.splitP 256 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 13904 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 512 (.splitA 15488 .leaf .leaf) .leaf) (.splitP 512 (.splitP 256 .leaf .leaf) .leaf)))) (.splitA 15408 (.splitQ 14304 (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 14304 (.splitA 15568 (.splitP 512 .leaf .leaf) (.splitP 512 (.splitA 15648 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 512 .leaf .leaf) (.splitP 512 (.splitQ 14384 .leaf .leaf) .leaf)))))
theorem outCapPass122 : outCapTree122.check outCapBox122=true := by
  decide +kernel
theorem outCapCert122 : outCapBox122.Certified :=
  outward_count_tree_sound outCapTree122 outCapPass122

def outCapBox124 : OutwardCountBox := ⟨0,1024,13824,14144,15728,16384⟩
def outCapTree124 : OutwardCountTree := (.splitA 16048 (.splitQ 13984 (.splitA 15888 (.splitP 512 (.splitA 15808 .leaf .leaf) .leaf) (.splitP 512 (.splitA 15968 (.splitQ 13904 .leaf .leaf) (.splitQ 13904 .leaf .leaf)) .leaf)) (.splitA 15888 (.splitP 512 (.splitQ 14064 .leaf .leaf) .leaf) (.splitP 512 (.splitA 15968 .leaf .leaf) .leaf))) (.splitQ 13984 (.splitA 16208 (.splitP 512 (.splitA 16128 (.splitP 256 .leaf .leaf) (.splitP 256 .leaf .leaf)) .leaf) (.splitP 512 (.splitQ 13904 (.splitA 16288 .leaf .leaf) (.splitP 256 .leaf .leaf)) (.splitP 896 .leaf .skip))) (.splitA 16208 (.splitP 512 (.splitA 16128 .leaf (.splitQ 14064 .leaf .leaf)) .leaf) (.splitP 512 (.splitA 16288 (.splitQ 14064 .leaf .leaf) (.splitQ 14064 .leaf .leaf)) .leaf))))
theorem outCapPass124 : outCapTree124.check outCapBox124=true := by
  decide +kernel
theorem outCapCert124 : outCapBox124.Certified :=
  outward_count_tree_sound outCapTree124 outCapPass124

end SharpKL
