import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox361 : OutwardCountBox := ⟨0,8192,231424,262144,7168,10240⟩
def outCapTree361 : OutwardCountTree := (.splitP 4096 (.splitA 8704 (.splitQ 246784 (.splitP 2048 (.splitA 7936 .leaf .leaf) (.splitA 7936 .leaf .leaf)) (.splitP 2048 (.splitA 7936 .leaf .leaf) (.splitA 7936 .leaf .leaf))) (.splitQ 246784 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 246784 (.splitA 8704 (.splitP 6144 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf)) (.splitP 6144 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf))) (.splitA 8704 (.splitP 6144 (.splitQ 254464 .leaf .leaf) (.splitQ 254464 .leaf .leaf)) (.splitP 6144 (.splitQ 254464 .leaf .leaf) (.splitQ 254464 .leaf .leaf)))))
theorem outCapPass361 : outCapTree361.check outCapBox361=true := by
  decide +kernel
theorem outCapCert361 : outCapBox361.Certified :=
  outward_count_tree_sound outCapTree361 outCapPass361

def outCapBox365 : OutwardCountBox := ⟨0,8192,139264,154624,10240,16384⟩
def outCapTree365 : OutwardCountTree := (.splitA 13312 (.splitP 4096 (.splitQ 146944 (.splitA 11776 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 11776 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 146944 (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 146944 (.splitP 2048 (.splitA 14848 .leaf .leaf) (.splitA 14848 .leaf .leaf)) (.splitP 2048 .leaf .leaf)) (.splitQ 146944 (.splitP 6144 (.splitA 14848 .leaf .leaf) (.splitA 14848 .leaf .leaf)) (.splitP 6144 (.splitA 14848 .leaf .leaf) (.splitA 14848 .leaf .leaf)))))
theorem outCapPass365 : outCapTree365.check outCapBox365=true := by
  decide +kernel
theorem outCapCert365 : outCapBox365.Certified :=
  outward_count_tree_sound outCapTree365 outCapPass365

def outCapBox366 : OutwardCountBox := ⟨0,8192,154624,169984,10240,16384⟩
def outCapTree366 : OutwardCountTree := (.splitA 13312 (.splitP 4096 (.splitA 11776 (.splitQ 162304 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 162304 (.splitP 2048 .leaf .leaf) .leaf)) (.splitQ 162304 (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 162304 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 162304 (.splitP 6144 .leaf (.splitA 14848 .leaf .leaf)) (.splitP 6144 .leaf (.splitA 14848 .leaf .leaf)))))
theorem outCapPass366 : outCapTree366.check outCapBox366=true := by
  decide +kernel
theorem outCapCert366 : outCapBox366.Certified :=
  outward_count_tree_sound outCapTree366 outCapPass366

def outCapBox367 : OutwardCountBox := ⟨0,8192,169984,200704,10240,16384⟩
def outCapTree367 : OutwardCountTree := (.splitQ 185344 (.splitA 13312 (.splitP 4096 (.splitA 11776 (.splitQ 177664 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 177664 .leaf .leaf)) (.splitQ 177664 (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 177664 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 177664 (.splitP 6144 .leaf (.splitA 14848 .leaf .leaf)) (.splitP 6144 .leaf .leaf)))) (.splitA 13312 (.splitP 4096 (.splitA 11776 (.splitQ 193024 (.splitP 2048 .leaf .leaf) .leaf) (.splitQ 193024 .leaf .leaf)) (.splitQ 193024 (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 193024 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 193024 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass367 : outCapTree367.check outCapBox367=true := by
  decide +kernel
theorem outCapCert367 : outCapBox367.Certified :=
  outward_count_tree_sound outCapTree367 outCapPass367

def outCapBox369 : OutwardCountBox := ⟨0,8192,200704,231424,10240,16384⟩
def outCapTree369 : OutwardCountTree := (.splitQ 216064 (.splitA 13312 (.splitP 4096 (.splitA 11776 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 6144 (.splitA 11776 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitQ 208384 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 208384 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 208384 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitA 13312 (.splitP 4096 (.splitA 11776 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitP 6144 (.splitA 11776 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitQ 223744 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitQ 223744 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 223744 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass369 : outCapTree369.check outCapBox369=true := by
  decide +kernel
theorem outCapCert369 : outCapBox369.Certified :=
  outward_count_tree_sound outCapTree369 outCapPass369

def outCapBox370 : OutwardCountBox := ⟨0,8192,231424,262144,10240,16384⟩
def outCapTree370 : OutwardCountTree := (.splitA 13312 (.splitQ 246784 (.splitP 4096 (.splitA 11776 (.splitQ 239104 .leaf .leaf) (.splitQ 239104 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitQ 239104 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf)))) (.splitP 4096 (.splitA 11776 (.splitP 2048 .leaf .leaf) (.splitQ 254464 .leaf .leaf)) (.splitP 6144 (.splitA 11776 .leaf .leaf) (.splitQ 254464 (.splitA 11776 .leaf .leaf) (.splitA 11776 .leaf .leaf))))) (.splitQ 246784 (.splitP 4096 (.splitQ 239104 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 239104 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf))) (.splitP 4096 (.splitQ 254464 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 6144 (.splitQ 254464 .leaf .leaf) (.splitQ 254464 .leaf .leaf)))))
theorem outCapPass370 : outCapTree370.check outCapBox370=true := by
  decide +kernel
theorem outCapCert370 : outCapBox370.Certified :=
  outward_count_tree_sound outCapTree370 outCapPass370

end SharpKL
