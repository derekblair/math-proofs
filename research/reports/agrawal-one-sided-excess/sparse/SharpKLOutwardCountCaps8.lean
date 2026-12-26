import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox194 : OutwardCountBox := ⟨4096,8192,166144,200704,2944,4096⟩
def outCapTree194 : OutwardCountTree := (.splitA 3520 (.splitQ 183296 (.splitP 6144 (.splitA 3232 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf)) (.splitA 3232 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf))) (.splitP 6144 (.splitA 3232 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitA 3232 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)))) (.splitQ 183296 (.splitP 6144 (.splitQ 174592 (.splitA 3808 .leaf .leaf) (.splitA 3808 .leaf .leaf)) (.splitQ 174592 .leaf .leaf)) (.splitP 6144 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf))))
theorem outCapPass194 : outCapTree194.check outCapBox194=true := by
  decide +kernel
theorem outCapCert194 : outCapBox194.Certified :=
  outward_count_tree_sound outCapTree194 outCapPass194

def outCapBox198 : OutwardCountBox := ⟨0,8192,200704,262144,1024,1408⟩
def outCapTree198 : OutwardCountTree := (.splitQ 231424 (.splitA 1312 (.splitP 6144 (.splitA 1232 (.splitP 4608 (.splitA 1168 .leaf .leaf) (.splitA 1168 .leaf .leaf)) (.splitP 3072 .leaf (.splitQ 216064 .leaf .leaf))) (.splitA 1168 (.splitQ 216064 .leaf .leaf) (.splitQ 216064 .leaf .leaf))) (.splitP 4096 (.splitQ 216064 .leaf (.splitP 2048 .leaf .leaf)) (.splitQ 216064 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitA 1216 (.splitP 6144 (.splitP 3072 (.splitA 1120 .leaf .leaf) (.splitA 1120 .leaf (.splitQ 246784 .leaf .leaf))) (.splitA 1120 (.splitQ 246784 .leaf .leaf) (.splitQ 246784 .leaf .leaf))) (.splitP 4096 (.splitQ 246784 (.splitA 1312 .leaf (.splitP 2048 .leaf .leaf)) (.splitA 1312 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 6144 (.splitQ 246784 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 246784 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf))))))
theorem outCapPass198 : outCapTree198.check outCapBox198=true := by
  decide +kernel
theorem outCapCert198 : outCapBox198.Certified :=
  outward_count_tree_sound outCapTree198 outCapPass198

def outCapBox200 : OutwardCountBox := ⟨0,8192,200704,231424,1408,1792⟩
def outCapTree200 : OutwardCountTree := (.splitP 4096 (.splitA 1600 (.splitQ 216064 (.splitP 2048 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitP 2048 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitQ 216064 (.splitP 2048 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)) (.splitP 2048 (.splitA 1696 .leaf (.splitQ 223744 .leaf .leaf)) (.splitA 1696 .leaf (.splitQ 223744 .leaf .leaf))))) (.splitA 1600 (.splitQ 216064 (.splitP 6144 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitP 6144 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitQ 216064 (.splitP 6144 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)) (.splitP 6144 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)))))
theorem outCapPass200 : outCapTree200.check outCapBox200=true := by
  decide +kernel
theorem outCapCert200 : outCapBox200.Certified :=
  outward_count_tree_sound outCapTree200 outCapPass200

def outCapBox201 : OutwardCountBox := ⟨0,8192,231424,262144,1408,1792⟩
def outCapTree201 : OutwardCountTree := (.splitP 4096 (.splitA 1600 (.splitQ 246784 (.splitP 2048 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitP 2048 (.splitA 1504 .leaf (.splitQ 254464 .leaf .leaf)) (.splitA 1504 .leaf .leaf))) (.splitQ 246784 (.splitP 2048 (.splitA 1696 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf)) (.splitA 1696 .leaf .leaf)) (.splitP 2048 (.splitA 1696 (.splitQ 254464 .leaf .leaf) (.splitQ 254464 .leaf .leaf)) (.splitA 1696 .leaf .leaf)))) (.splitA 1600 (.splitP 6144 (.splitQ 246784 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitQ 246784 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitP 6144 (.splitQ 246784 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)) (.splitQ 246784 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)))))
theorem outCapPass201 : outCapTree201.check outCapBox201=true := by
  decide +kernel
theorem outCapCert201 : outCapBox201.Certified :=
  outward_count_tree_sound outCapTree201 outCapPass201

def outCapBox204 : OutwardCountBox := ⟨0,8192,200704,231424,1792,2176⟩
def outCapTree204 : OutwardCountTree := (.splitP 4096 (.splitA 1984 (.splitQ 216064 (.splitP 2048 (.splitA 1888 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitA 1888 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf))) (.splitP 2048 (.splitA 1888 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitA 1888 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)))) (.splitQ 216064 (.splitP 2048 (.splitA 2080 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitQ 208384 (.splitA 2080 .leaf .leaf) (.splitA 2080 .leaf .leaf))) (.splitP 2048 (.splitA 2080 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitA 2080 .leaf .leaf)))) (.splitQ 216064 (.splitA 1984 (.splitP 6144 (.splitA 1888 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 6144 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf))) (.splitA 1984 (.splitP 6144 (.splitA 1888 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitP 6144 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)))))
theorem outCapPass204 : outCapTree204.check outCapBox204=true := by
  decide +kernel
theorem outCapCert204 : outCapBox204.Certified :=
  outward_count_tree_sound outCapTree204 outCapPass204

def outCapBox205 : OutwardCountBox := ⟨0,8192,200704,231424,2176,2560⟩
def outCapTree205 : OutwardCountTree := (.splitP 4096 (.splitQ 216064 (.splitA 2368 (.splitP 2048 (.splitQ 208384 (.splitA 2272 .leaf .leaf) (.splitA 2272 .leaf .leaf)) (.splitQ 208384 .leaf .leaf)) (.splitP 2048 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf))) (.splitA 2368 (.splitP 2048 (.splitQ 223744 (.splitA 2272 .leaf .leaf) .leaf) (.splitQ 223744 .leaf .leaf)) (.splitP 2048 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)))) (.splitQ 216064 (.splitP 6144 (.splitA 2368 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitA 2368 (.splitQ 208384 .leaf .leaf) .leaf)) (.splitP 6144 (.splitA 2368 (.splitQ 223744 .leaf .leaf) .leaf) (.splitA 2368 .leaf .leaf))))
theorem outCapPass205 : outCapTree205.check outCapBox205=true := by
  decide +kernel
theorem outCapCert205 : outCapBox205.Certified :=
  outward_count_tree_sound outCapTree205 outCapPass205

def outCapBox207 : OutwardCountBox := ⟨0,8192,231424,262144,1792,2176⟩
def outCapTree207 : OutwardCountTree := (.splitP 4096 (.splitA 1984 (.splitQ 246784 (.splitP 2048 (.splitA 1888 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf)) (.splitA 1888 .leaf .leaf)) (.splitP 2048 (.splitA 1888 (.splitQ 254464 .leaf .leaf) .leaf) (.splitA 1888 .leaf .leaf))) (.splitQ 246784 (.splitP 2048 (.splitA 2080 (.splitQ 239104 .leaf .leaf) .leaf) (.splitA 2080 .leaf .leaf)) (.splitP 2048 (.splitA 2080 .leaf .leaf) (.splitA 2080 .leaf .leaf)))) (.splitA 1984 (.splitP 6144 (.splitQ 246784 (.splitA 1888 .leaf .leaf) (.splitA 1888 .leaf .leaf)) (.splitQ 246784 (.splitA 1888 .leaf .leaf) (.splitA 1888 .leaf .leaf))) (.splitQ 246784 (.splitP 6144 (.splitQ 239104 .leaf .leaf) .leaf) (.splitP 6144 (.splitA 2080 .leaf .leaf) .leaf))))
theorem outCapPass207 : outCapTree207.check outCapBox207=true := by
  decide +kernel
theorem outCapCert207 : outCapBox207.Certified :=
  outward_count_tree_sound outCapTree207 outCapPass207

def outCapBox208 : OutwardCountBox := ⟨0,8192,231424,262144,2176,2560⟩
def outCapTree208 : OutwardCountTree := (.splitP 4096 (.splitQ 246784 (.splitA 2368 (.splitP 2048 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf)) (.splitP 2048 (.splitQ 239104 .leaf .leaf) .leaf)) (.splitA 2368 (.splitP 2048 (.splitA 2272 .leaf .leaf) (.splitQ 254464 .leaf .leaf)) (.splitP 2048 (.splitQ 254464 .leaf .leaf) .leaf))) (.splitQ 246784 (.splitP 6144 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf)) (.splitP 6144 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf))))
theorem outCapPass208 : outCapTree208.check outCapBox208=true := by
  decide +kernel
theorem outCapCert208 : outCapBox208.Certified :=
  outward_count_tree_sound outCapTree208 outCapPass208

def outCapBox211 : OutwardCountBox := ⟨0,8192,200704,231424,2560,3328⟩
def outCapTree211 : OutwardCountTree := (.splitP 4096 (.splitA 2944 (.splitQ 216064 (.splitP 2048 (.splitA 2752 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitA 2752 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf))) (.splitP 2048 (.splitA 2752 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitA 2752 .leaf .leaf))) (.splitQ 216064 (.splitP 2048 (.splitA 3136 (.splitQ 208384 .leaf .leaf) .leaf) (.splitA 3136 .leaf .leaf)) (.splitP 2048 (.splitA 3136 .leaf .leaf) (.splitA 3136 .leaf .leaf)))) (.splitA 2944 (.splitQ 216064 (.splitP 6144 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitP 6144 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf))) (.splitQ 216064 (.splitP 6144 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 6144 (.splitQ 223744 .leaf .leaf) .leaf))))
theorem outCapPass211 : outCapTree211.check outCapBox211=true := by
  decide +kernel
theorem outCapCert211 : outCapBox211.Certified :=
  outward_count_tree_sound outCapTree211 outCapPass211

def outCapBox212 : OutwardCountBox := ⟨0,8192,231424,262144,2560,3328⟩
def outCapTree212 : OutwardCountTree := (.splitP 4096 (.splitA 2944 (.splitQ 246784 (.splitP 2048 (.splitA 2752 (.splitQ 239104 .leaf .leaf) .leaf) (.splitA 2752 .leaf .leaf)) (.splitP 2048 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf))) (.splitQ 246784 (.splitP 2048 (.splitA 3136 .leaf .leaf) (.splitA 3136 .leaf .leaf)) (.splitP 2048 (.splitA 3136 .leaf .leaf) .leaf))) (.splitA 2944 (.splitQ 246784 (.splitP 6144 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitP 6144 (.splitA 2752 .leaf .leaf) .leaf)) (.splitQ 246784 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf))))
theorem outCapPass212 : outCapTree212.check outCapBox212=true := by
  decide +kernel
theorem outCapCert212 : outCapBox212.Certified :=
  outward_count_tree_sound outCapTree212 outCapPass212

def outCapBox213 : OutwardCountBox := ⟨0,8192,200704,262144,3328,4096⟩
def outCapTree213 : OutwardCountTree := (.splitQ 231424 (.splitP 4096 (.splitQ 216064 (.splitA 3712 (.splitP 2048 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 2048 (.splitQ 208384 .leaf .leaf) .leaf)) (.splitA 3712 (.splitP 2048 (.splitQ 223744 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 216064 (.splitP 6144 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) (.splitP 6144 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)))) (.splitP 4096 (.splitQ 246784 (.splitA 3712 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 3712 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 246784 (.splitP 6144 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) (.splitP 6144 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)))))
theorem outCapPass213 : outCapTree213.check outCapBox213=true := by
  decide +kernel
theorem outCapCert213 : outCapBox213.Certified :=
  outward_count_tree_sound outCapTree213 outCapPass213

def outCapBox225 : OutwardCountBox := ⟨0,3456,16384,25856,4096,6400⟩
def outCapTree225 : OutwardCountTree := .leaf
theorem outCapPass225 : outCapTree225.check outCapBox225=true := by
  decide +kernel
theorem outCapCert225 : outCapBox225.Certified :=
  outward_count_tree_sound outCapTree225 outCapPass225

end SharpKL
