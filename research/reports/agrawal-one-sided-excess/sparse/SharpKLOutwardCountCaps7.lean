import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox172 : OutwardCountBox := ⟨0,8192,120576,140032,3520,4096⟩
def outCapTree172 : OutwardCountTree := (.splitP 4096 (.splitQ 130304 (.splitA 3808 (.splitP 2048 (.splitQ 125440 (.splitA 3664 .leaf .leaf) (.splitA 3664 .leaf .leaf)) (.splitQ 125440 .leaf .leaf)) (.splitP 2048 (.splitQ 125440 (.splitA 3952 .leaf .leaf) .leaf) (.splitQ 125440 .leaf .leaf))) (.splitA 3808 (.splitP 2048 (.splitQ 135168 (.splitA 3664 .leaf .leaf) .leaf) (.splitQ 135168 .leaf .leaf)) (.splitP 2048 (.splitQ 135168 .leaf .leaf) (.splitQ 135168 .leaf .leaf)))) (.splitQ 130304 (.splitA 3808 (.splitP 6144 (.splitQ 125440 .leaf .leaf) .leaf) (.splitP 6144 (.splitQ 125440 .leaf .leaf) .leaf)) (.splitP 6144 (.splitA 3808 (.splitQ 135168 .leaf .leaf) .leaf) (.splitA 3808 .leaf .leaf))))
theorem outCapPass172 : outCapTree172.check outCapBox172=true := by
  decide +kernel
theorem outCapCert172 : outCapBox172.Certified :=
  outward_count_tree_sound outCapTree172 outCapPass172

def outCapBox176 : OutwardCountBox := ⟨0,4096,140032,166144,1792,2368⟩
def outCapTree176 : OutwardCountTree := (.splitA 2080 (.splitQ 153088 (.splitA 1936 .leaf (.splitP 2048 .leaf .leaf)) (.splitA 1936 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf (.splitQ 159488 .leaf .leaf)))) (.splitQ 153088 (.splitP 2048 (.splitA 2224 .leaf (.splitQ 146432 .leaf .leaf)) (.splitA 2224 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf))) (.splitP 2048 (.splitA 2224 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitA 2224 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)))))
theorem outCapPass176 : outCapTree176.check outCapBox176=true := by
  decide +kernel
theorem outCapCert176 : outCapBox176.Certified :=
  outward_count_tree_sound outCapTree176 outCapPass176

def outCapBox177 : OutwardCountBox := ⟨4096,8192,140032,166144,1792,2368⟩
def outCapTree177 : OutwardCountTree := (.splitA 2080 (.splitQ 153088 (.splitP 6144 (.splitA 1936 .leaf .leaf) (.splitA 1936 .leaf .leaf)) (.splitP 6144 (.splitA 1936 .leaf (.splitQ 159488 .leaf .leaf)) (.splitA 1936 .leaf (.splitQ 159488 .leaf .leaf)))) (.splitQ 153088 (.splitP 6144 (.splitA 2224 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf)) (.splitA 2224 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf))) (.splitP 6144 (.splitA 2224 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitA 2224 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)))))
theorem outCapPass177 : outCapTree177.check outCapBox177=true := by
  decide +kernel
theorem outCapCert177 : outCapBox177.Certified :=
  outward_count_tree_sound outCapTree177 outCapPass177

def outCapBox179 : OutwardCountBox := ⟨0,4096,140032,166144,2368,2944⟩
def outCapTree179 : OutwardCountTree := (.splitA 2656 (.splitQ 153088 (.splitP 2048 (.splitA 2512 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf)) (.splitA 2512 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf))) (.splitP 2048 (.splitA 2512 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitA 2512 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)))) (.splitQ 153088 (.splitP 2048 (.splitQ 146432 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 146432 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf))) (.splitP 2048 (.splitA 2800 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitQ 159488 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)))))
theorem outCapPass179 : outCapTree179.check outCapBox179=true := by
  decide +kernel
theorem outCapCert179 : outCapBox179.Certified :=
  outward_count_tree_sound outCapTree179 outCapPass179

def outCapBox180 : OutwardCountBox := ⟨4096,8192,140032,166144,2368,2944⟩
def outCapTree180 : OutwardCountTree := (.splitQ 153088 (.splitA 2656 (.splitP 6144 (.splitA 2512 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf)) (.splitQ 146432 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf))) (.splitP 6144 (.splitQ 146432 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 146432 .leaf .leaf))) (.splitA 2656 (.splitP 6144 (.splitA 2512 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitQ 159488 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf))) (.splitP 6144 (.splitQ 159488 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 159488 .leaf .leaf))))
theorem outCapPass180 : outCapTree180.check outCapBox180=true := by
  decide +kernel
theorem outCapCert180 : outCapBox180.Certified :=
  outward_count_tree_sound outCapTree180 outCapPass180

def outCapBox182 : OutwardCountBox := ⟨0,8192,140032,166144,2944,3520⟩
def outCapTree182 : OutwardCountTree := (.splitP 4096 (.splitQ 153088 (.splitA 3232 (.splitP 2048 (.splitQ 146432 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf)) (.splitQ 146432 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf))) (.splitP 2048 (.splitQ 146432 (.splitA 3376 .leaf .leaf) (.splitA 3376 .leaf .leaf)) (.splitQ 146432 (.splitA 3376 .leaf .leaf) .leaf))) (.splitA 3232 (.splitP 2048 (.splitQ 159488 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf)) (.splitQ 159488 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf))) (.splitP 2048 (.splitQ 159488 (.splitA 3376 .leaf .leaf) (.splitA 3376 .leaf .leaf)) (.splitQ 159488 .leaf .leaf)))) (.splitQ 153088 (.splitA 3232 (.splitP 6144 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf)) (.splitP 6144 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf))) (.splitP 6144 (.splitA 3232 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitA 3232 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)))))
theorem outCapPass182 : outCapTree182.check outCapBox182=true := by
  decide +kernel
theorem outCapCert182 : outCapBox182.Certified :=
  outward_count_tree_sound outCapTree182 outCapPass182

def outCapBox183 : OutwardCountBox := ⟨0,8192,140032,166144,3520,4096⟩
def outCapTree183 : OutwardCountTree := (.splitP 4096 (.splitQ 153088 (.splitA 3808 (.splitP 2048 (.splitQ 146432 (.splitA 3664 .leaf .leaf) .leaf) (.splitQ 146432 .leaf .leaf)) (.splitP 2048 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf))) (.splitA 3808 (.splitP 2048 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)) (.splitP 2048 (.splitQ 159488 .leaf .leaf) (.splitQ 159488 .leaf .leaf)))) (.splitQ 153088 (.splitP 6144 (.splitA 3808 (.splitQ 146432 .leaf .leaf) (.splitQ 146432 .leaf .leaf)) (.splitQ 146432 (.splitA 3808 .leaf .leaf) .leaf)) (.splitP 6144 (.splitA 3808 (.splitQ 159488 .leaf .leaf) .leaf) (.splitA 3808 .leaf .leaf))))
theorem outCapPass183 : outCapTree183.check outCapBox183=true := by
  decide +kernel
theorem outCapCert183 : outCapBox183.Certified :=
  outward_count_tree_sound outCapTree183 outCapPass183

def outCapBox187 : OutwardCountBox := ⟨0,4096,166144,200704,1792,2368⟩
def outCapTree187 : OutwardCountTree := (.splitA 2080 (.splitQ 183296 (.splitA 1936 (.splitP 2048 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf)) (.splitP 2048 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf))) (.splitA 1936 (.splitP 2048 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitP 2048 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)))) (.splitQ 183296 (.splitP 2048 (.splitA 2224 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf (.splitQ 178944 .leaf .leaf))) (.splitA 2224 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf))) (.splitA 2224 (.splitP 2048 (.splitQ 192000 (.splitA 2144 .leaf .leaf) (.splitA 2144 .leaf .leaf)) (.splitQ 192000 .leaf .leaf)) (.splitP 2048 (.splitQ 192000 (.splitA 2288 .leaf .leaf) .leaf) (.splitQ 192000 .leaf .leaf)))))
theorem outCapPass187 : outCapTree187.check outCapBox187=true := by
  decide +kernel
theorem outCapCert187 : outCapBox187.Certified :=
  outward_count_tree_sound outCapTree187 outCapPass187

def outCapBox188 : OutwardCountBox := ⟨4096,8192,166144,200704,1792,2368⟩
def outCapTree188 : OutwardCountTree := (.splitA 2080 (.splitQ 183296 (.splitP 6144 (.splitA 1936 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf)) (.splitA 1936 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf))) (.splitP 6144 (.splitA 1936 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitA 1936 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)))) (.splitQ 183296 (.splitP 6144 (.splitA 2224 (.splitQ 174592 .leaf .leaf) (.splitQ 174592 .leaf .leaf)) (.splitQ 174592 (.splitA 2224 .leaf .leaf) (.splitA 2224 .leaf .leaf))) (.splitP 6144 (.splitA 2224 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitQ 192000 (.splitA 2224 .leaf .leaf) (.splitA 2224 .leaf .leaf)))))
theorem outCapPass188 : outCapTree188.check outCapBox188=true := by
  decide +kernel
theorem outCapCert188 : outCapBox188.Certified :=
  outward_count_tree_sound outCapTree188 outCapPass188

def outCapBox190 : OutwardCountBox := ⟨0,4096,166144,200704,2368,2944⟩
def outCapTree190 : OutwardCountTree := (.splitQ 183296 (.splitA 2656 (.splitP 2048 (.splitQ 174592 (.splitA 2512 (.splitQ 170240 .leaf .leaf) .leaf) (.splitA 2512 (.splitQ 178944 .leaf .leaf) .leaf)) (.splitQ 174592 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf))) (.splitP 2048 (.splitQ 174592 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 174592 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)))) (.splitA 2656 (.splitP 2048 (.splitA 2512 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitQ 192000 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf))) (.splitP 2048 (.splitQ 192000 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 192000 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)))))
theorem outCapPass190 : outCapTree190.check outCapBox190=true := by
  decide +kernel
theorem outCapCert190 : outCapBox190.Certified :=
  outward_count_tree_sound outCapTree190 outCapPass190

def outCapBox191 : OutwardCountBox := ⟨4096,8192,166144,200704,2368,2944⟩
def outCapTree191 : OutwardCountTree := (.splitQ 183296 (.splitA 2656 (.splitP 6144 (.splitQ 174592 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf)) (.splitQ 174592 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf))) (.splitP 6144 (.splitQ 174592 (.splitA 2800 .leaf .leaf) (.splitA 2800 .leaf .leaf)) (.splitQ 174592 .leaf .leaf))) (.splitA 2656 (.splitP 6144 (.splitQ 192000 (.splitA 2512 .leaf .leaf) (.splitA 2512 .leaf .leaf)) (.splitQ 192000 .leaf .leaf)) (.splitP 6144 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf))))
theorem outCapPass191 : outCapTree191.check outCapBox191=true := by
  decide +kernel
theorem outCapCert191 : outCapBox191.Certified :=
  outward_count_tree_sound outCapTree191 outCapPass191

def outCapBox193 : OutwardCountBox := ⟨0,4096,166144,200704,2944,4096⟩
def outCapTree193 : OutwardCountTree := (.splitA 3520 (.splitQ 183296 (.splitA 3232 (.splitP 2048 (.splitQ 174592 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf)) (.splitQ 174592 (.splitA 3088 .leaf .leaf) .leaf)) (.splitP 2048 (.splitQ 174592 (.splitA 3376 .leaf .leaf) .leaf) (.splitQ 174592 .leaf .leaf))) (.splitA 3232 (.splitP 2048 (.splitQ 192000 (.splitA 3088 .leaf .leaf) (.splitA 3088 .leaf .leaf)) (.splitQ 192000 .leaf .leaf)) (.splitP 2048 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)))) (.splitQ 183296 (.splitA 3808 (.splitQ 174592 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 174592 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 2048 (.splitA 3808 (.splitQ 192000 .leaf .leaf) (.splitQ 192000 .leaf .leaf)) (.splitA 3808 (.splitQ 192000 .leaf .leaf) .leaf))))
theorem outCapPass193 : outCapTree193.check outCapBox193=true := by
  decide +kernel
theorem outCapCert193 : outCapBox193.Certified :=
  outward_count_tree_sound outCapTree193 outCapPass193

end SharpKL
