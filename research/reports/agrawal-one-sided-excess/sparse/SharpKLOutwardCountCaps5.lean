import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox125 : OutwardCountBox := ⟨0,1024,14144,14464,15728,16384⟩
def outCapTree125 : OutwardCountTree := (.splitA 16048 (.splitQ 14304 (.splitA 15888 (.splitP 512 (.splitP 256 .leaf .leaf) .leaf) (.splitP 512 (.splitA 15968 .leaf .leaf) .leaf)) (.splitA 15888 (.splitP 512 (.splitQ 14384 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 14384 .leaf .leaf) .leaf))) (.splitA 16208 (.splitQ 14304 (.splitP 512 (.splitA 16128 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 14384 .leaf .leaf) .leaf)) (.splitQ 14304 (.splitP 512 (.splitP 256 (.splitA 16288 .leaf .leaf) .leaf) .leaf) (.splitP 512 (.splitQ 14384 .leaf .leaf) .leaf))))
theorem outCapPass125 : outCapTree125.check outCapBox125=true := by
  decide +kernel
theorem outCapCert125 : outCapBox125.Certified :=
  outward_count_tree_sound outCapTree125 outCapPass125

def outCapBox127 : OutwardCountBox := ⟨0,1024,14464,15104,15088,15728⟩
def outCapTree127 : OutwardCountTree := (.splitA 15408 (.splitQ 14784 (.splitA 15248 (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitP 512 (.splitQ 14624 .leaf .leaf) .leaf)) (.splitA 15248 (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf) (.splitQ 14944 (.splitP 512 .leaf .leaf) .leaf))) (.splitQ 14784 (.splitA 15568 (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitA 15568 (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf))))
theorem outCapPass127 : outCapTree127.check outCapBox127=true := by
  decide +kernel
theorem outCapCert127 : outCapBox127.Certified :=
  outward_count_tree_sound outCapTree127 outCapPass127

def outCapBox128 : OutwardCountBox := ⟨0,1024,14464,15104,15728,16384⟩
def outCapTree128 : OutwardCountTree := (.splitA 16048 (.splitQ 14784 (.splitA 15888 (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitA 15888 (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf))) (.splitQ 14784 (.splitA 16208 (.splitQ 14624 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitQ 14624 (.splitP 512 (.splitA 16288 .leaf .leaf) .leaf) (.splitP 512 .leaf .leaf))) (.splitA 16208 (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 14944 .leaf .leaf) .leaf))))
theorem outCapPass128 : outCapTree128.check outCapBox128=true := by
  decide +kernel
theorem outCapCert128 : outCapBox128.Certified :=
  outward_count_tree_sound outCapTree128 outCapPass128

def outCapBox130 : OutwardCountBox := ⟨0,1024,15104,16384,15088,15728⟩
def outCapTree130 : OutwardCountTree := (.splitQ 15744 (.splitA 15408 (.splitQ 15424 (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 15248 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 15424 (.splitA 15568 (.splitP 512 .leaf .leaf) (.splitP 512 (.splitQ 15264 .leaf .leaf) .leaf)) (.splitP 512 (.splitA 15568 .leaf .leaf) .leaf))) (.splitA 15408 (.splitQ 16064 (.splitA 15248 .leaf .leaf) (.splitA 15248 .leaf .leaf)) (.splitQ 16064 (.splitA 15568 .leaf (.splitP 512 .leaf .leaf)) (.splitA 15568 .leaf .leaf))))
theorem outCapPass130 : outCapTree130.check outCapBox130=true := by
  decide +kernel
theorem outCapCert130 : outCapBox130.Certified :=
  outward_count_tree_sound outCapTree130 outCapPass130

def outCapBox131 : OutwardCountBox := ⟨0,1024,15104,16384,15728,16384⟩
def outCapTree131 : OutwardCountTree := (.splitQ 15744 (.splitA 16048 (.splitQ 15424 (.splitA 15888 (.splitP 512 (.splitQ 15264 .leaf .leaf) .leaf) (.splitP 512 (.splitQ 15264 .leaf .leaf) .leaf)) (.splitA 15888 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf))) (.splitQ 15424 (.splitP 512 (.splitA 16208 (.splitQ 15264 .leaf .leaf) (.splitQ 15264 .leaf .leaf)) (.splitA 16208 .leaf .leaf)) (.splitA 16208 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)))) (.splitA 16048 (.splitQ 16064 (.splitA 15888 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitQ 16064 (.splitA 16208 .leaf (.splitP 512 .leaf .leaf)) (.splitA 16208 .leaf .leaf))))
theorem outCapPass131 : outCapTree131.check outCapBox131=true := by
  decide +kernel
theorem outCapCert131 : outCapBox131.Certified :=
  outward_count_tree_sound outCapTree131 outCapPass131

def outCapBox132 : OutwardCountBox := ⟨1024,2048,11264,16384,0,16384⟩
def outCapTree132 : OutwardCountTree := .skip
theorem outCapPass132 : outCapTree132.check outCapBox132=true := by
  decide +kernel
theorem outCapCert132 : outCapBox132.Certified :=
  outward_count_tree_sound outCapTree132 outCapPass132

def outCapBox133 : OutwardCountBox := ⟨2048,8192,11264,16384,0,16384⟩
def outCapTree133 : OutwardCountTree := .skip
theorem outCapPass133 : outCapTree133.check outCapBox133=true := by
  decide +kernel
theorem outCapCert133 : outCapBox133.Certified :=
  outward_count_tree_sound outCapTree133 outCapPass133

def outCapBox136 : OutwardCountBox := ⟨0,8192,16384,262144,0,1024⟩
def outCapTree136 : OutwardCountTree := (.splitA 256 .leaf (.splitQ 77824 .leaf (.splitQ 169984 .leaf (.splitA 448 .leaf (.splitA 592 .leaf (.splitQ 193024 .leaf (.splitA 688 .leaf (.splitQ 244736 (.splitA 768 .leaf (.splitQ 231680 .leaf (.splitP 6144 .leaf .leaf))) (.splitA 928 .leaf (.splitP 6144 .leaf .leaf))))))))))
theorem outCapPass136 : outCapTree136.check outCapBox136=true := by
  decide +kernel
theorem outCapCert136 : outCapBox136.Certified :=
  outward_count_tree_sound outCapTree136 outCapPass136

def outCapBox139 : OutwardCountBox := ⟨0,8192,16384,62464,1024,4096⟩
def outCapTree139 : OutwardCountTree := (.splitP 4096 (.splitA 1792 .leaf (.splitQ 27904 .leaf (.splitA 2368 .leaf (.splitQ 36352 .leaf (.splitA 2800 .leaf (.splitQ 42752 .leaf (.splitA 3120 .leaf (.splitQ 57344 .leaf (.splitA 3840 .leaf .leaf))))))))) .skip)
theorem outCapPass139 : outCapTree139.check outCapBox139=true := by
  decide +kernel
theorem outCapCert139 : outCapBox139.Certified :=
  outward_count_tree_sound outCapTree139 outCapPass139

def outCapBox142 : OutwardCountBox := ⟨0,8192,62464,97024,1024,1792⟩
def outCapTree142 : OutwardCountTree := .leaf
theorem outCapPass142 : outCapTree142.check outCapBox142=true := by
  decide +kernel
theorem outCapCert142 : outCapBox142.Certified :=
  outward_count_tree_sound outCapTree142 outCapPass142

def outCapBox144 : OutwardCountBox := ⟨0,8192,97024,174592,1024,1792⟩
def outCapTree144 : OutwardCountTree := (.splitQ 116224 .leaf (.splitA 1216 .leaf (.splitQ 160000 (.splitA 1360 .leaf (.splitQ 148992 (.splitQ 140800 (.splitP 6144 (.splitA 1456 .leaf (.splitQ 134656 .leaf .leaf)) (.splitA 1680 .leaf .leaf)) (.splitP 6144 (.splitA 1680 .leaf .leaf) (.splitA 1568 .leaf .leaf))) (.splitP 6144 (.splitA 1680 (.splitA 1600 .leaf .leaf) (.splitP 3072 .leaf .leaf)) (.splitA 1568 .leaf .leaf)))) (.splitA 1648 (.splitA 1536 (.splitP 6144 (.splitA 1456 .leaf .leaf) (.splitA 1376 .leaf .leaf)) (.splitP 4096 .leaf (.splitP 6144 .leaf .leaf))) (.splitP 4096 (.splitP 2048 .leaf .leaf) (.splitP 6144 .leaf .leaf))))))
theorem outCapPass144 : outCapTree144.check outCapBox144=true := by
  decide +kernel
theorem outCapCert144 : outCapBox144.Certified :=
  outward_count_tree_sound outCapTree144 outCapPass144

def outCapBox145 : OutwardCountBox := ⟨0,8192,174592,200704,1024,1792⟩
def outCapTree145 : OutwardCountTree := (.splitA 1600 (.splitA 1456 (.splitA 1344 (.splitP 6144 (.splitA 1264 .leaf .leaf) (.splitA 1184 .leaf (.splitQ 187648 .leaf .leaf))) (.splitP 6144 (.splitP 3072 .leaf (.splitQ 187648 .leaf .leaf)) (.splitQ 187648 .leaf .leaf))) (.splitP 4096 (.splitQ 187648 .leaf (.splitP 2048 .leaf .leaf)) (.splitQ 187648 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitQ 187648 (.splitP 2048 .leaf (.splitA 1696 .leaf .leaf)) (.splitP 2048 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf))) (.splitQ 187648 (.splitP 6144 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)) (.splitP 6144 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)))))
theorem outCapPass145 : outCapTree145.check outCapBox145=true := by
  decide +kernel
theorem outCapCert145 : outCapBox145.Certified :=
  outward_count_tree_sound outCapTree145 outCapPass145

end SharpKL
