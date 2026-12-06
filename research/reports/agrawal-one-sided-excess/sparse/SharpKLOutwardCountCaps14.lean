import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox338 : OutwardCountBox := ⟨0,8192,108544,139264,9472,11776⟩
def outCapTree338 : OutwardCountTree := (.splitQ 123904 (.splitP 4096 (.splitQ 116224 (.splitA 10624 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 10624 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 116224 (.splitP 7168 (.splitA 10624 .leaf .leaf) .skip) (.splitA 10624 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitQ 131584 (.splitA 10624 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 10624 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 131584 (.splitP 6144 (.splitA 10624 .leaf .leaf) (.splitA 10624 .leaf .leaf)) (.splitP 6144 (.splitA 10624 .leaf .leaf) (.splitA 10624 .leaf .leaf)))))
theorem outCapPass338 : outCapTree338.check outCapBox338=true := by
  decide +kernel
theorem outCapCert338 : outCapBox338.Certified :=
  outward_count_tree_sound outCapTree338 outCapPass338

def outCapBox339 : OutwardCountBox := ⟨0,8192,108544,139264,11776,16384⟩
def outCapTree339 : OutwardCountTree := (.splitQ 123904 (.splitP 4096 (.splitA 14080 (.splitQ 116224 (.splitP 2048 (.splitA 12928 .leaf .leaf) (.splitA 12928 .leaf .leaf)) (.splitP 2048 .leaf .leaf)) (.splitQ 116224 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 116224 (.splitP 7168 (.splitA 14080 (.splitA 12928 .leaf .leaf) (.splitQ 112384 .leaf .leaf)) .skip) (.splitA 14080 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitA 14080 (.splitQ 131584 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 131584 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 14080 (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)) (.splitQ 131584 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass339 : outCapTree339.check outCapBox339=true := by
  decide +kernel
theorem outCapCert339 : outCapBox339.Certified :=
  outward_count_tree_sound outCapTree339 outCapPass339

def outCapBox346 : OutwardCountBox := ⟨0,4096,139264,169984,4096,5632⟩
def outCapTree346 : OutwardCountTree := (.splitA 4864 (.splitQ 154624 (.splitA 4480 (.splitQ 146944 (.splitP 2048 (.splitA 4288 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 146944 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 4480 (.splitP 2048 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf)) (.splitP 2048 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf)))) (.splitQ 154624 (.splitQ 146944 (.splitP 2048 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf)) (.splitP 2048 (.splitA 5248 .leaf .leaf) .leaf)) (.splitQ 162304 (.splitP 2048 (.splitA 5248 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))))
theorem outCapPass346 : outCapTree346.check outCapBox346=true := by
  decide +kernel
theorem outCapCert346 : outCapBox346.Certified :=
  outward_count_tree_sound outCapTree346 outCapPass346

def outCapBox347 : OutwardCountBox := ⟨4096,8192,139264,169984,4096,5632⟩
def outCapTree347 : OutwardCountTree := (.splitQ 154624 (.splitA 4864 (.splitP 6144 (.splitQ 146944 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitQ 146944 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))) (.splitP 6144 (.splitQ 146944 .leaf .leaf) (.splitQ 146944 .leaf .leaf))) (.splitA 4864 (.splitP 6144 (.splitA 4480 (.splitQ 162304 .leaf .leaf) .leaf) (.splitQ 162304 .leaf .leaf)) (.splitP 6144 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf))))
theorem outCapPass347 : outCapTree347.check outCapBox347=true := by
  decide +kernel
theorem outCapCert347 : outCapBox347.Certified :=
  outward_count_tree_sound outCapTree347 outCapPass347

def outCapBox348 : OutwardCountBox := ⟨0,8192,139264,169984,5632,7168⟩
def outCapTree348 : OutwardCountTree := (.splitQ 154624 (.splitP 4096 (.splitA 6400 (.splitQ 146944 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 146944 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 6144 (.splitA 6400 (.splitQ 146944 .leaf .leaf) (.splitQ 146944 .leaf .leaf)) (.splitQ 146944 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)))) (.splitP 4096 (.splitA 6400 (.splitQ 162304 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitQ 162304 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitP 6144 (.splitA 6400 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf)) (.splitA 6400 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf)))))
theorem outCapPass348 : outCapTree348.check outCapBox348=true := by
  decide +kernel
theorem outCapCert348 : outCapBox348.Certified :=
  outward_count_tree_sound outCapTree348 outCapPass348

def outCapBox350 : OutwardCountBox := ⟨0,8192,169984,200704,4096,5632⟩
def outCapTree350 : OutwardCountTree := (.splitP 4096 (.splitA 4864 (.splitQ 185344 (.splitA 4480 (.splitP 2048 (.splitQ 177664 .leaf .leaf) (.splitQ 177664 .leaf .leaf)) (.splitP 2048 (.splitQ 177664 .leaf .leaf) .leaf)) (.splitA 4480 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 185344 (.splitP 2048 (.splitQ 177664 .leaf .leaf) (.splitQ 177664 .leaf .leaf)) (.splitP 2048 (.splitQ 193024 .leaf .leaf) (.splitQ 193024 .leaf .leaf)))) (.splitQ 185344 (.splitA 4864 (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitQ 177664 .leaf .leaf)) (.splitP 6144 (.splitQ 177664 .leaf .leaf) (.splitQ 177664 .leaf .leaf))) (.splitA 4864 (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitQ 193024 .leaf .leaf)) (.splitP 6144 (.splitQ 193024 .leaf .leaf) (.splitQ 193024 .leaf .leaf)))))
theorem outCapPass350 : outCapTree350.check outCapBox350=true := by
  decide +kernel
theorem outCapCert350 : outCapBox350.Certified :=
  outward_count_tree_sound outCapTree350 outCapPass350

def outCapBox351 : OutwardCountBox := ⟨0,8192,169984,200704,5632,7168⟩
def outCapTree351 : OutwardCountTree := (.splitP 4096 (.splitQ 185344 (.splitA 6400 (.splitP 2048 (.splitQ 177664 .leaf .leaf) (.splitQ 177664 .leaf .leaf)) (.splitQ 177664 .leaf .leaf)) (.splitA 6400 (.splitP 2048 (.splitQ 193024 .leaf .leaf) .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 185344 (.splitP 6144 (.splitA 6400 (.splitQ 177664 .leaf .leaf) .leaf) (.splitA 6400 (.splitQ 177664 .leaf .leaf) .leaf)) (.splitP 6144 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf))))
theorem outCapPass351 : outCapTree351.check outCapBox351=true := by
  decide +kernel
theorem outCapCert351 : outCapBox351.Certified :=
  outward_count_tree_sound outCapTree351 outCapPass351

def outCapBox353 : OutwardCountBox := ⟨0,8192,139264,169984,7168,10240⟩
def outCapTree353 : OutwardCountTree := (.splitQ 154624 (.splitP 4096 (.splitA 8704 (.splitQ 146944 (.splitA 7936 (.splitP 2048 .leaf .leaf) .leaf) (.splitA 7936 .leaf .leaf)) (.splitQ 146944 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8704 (.splitQ 146944 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)) (.splitQ 146944 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitA 8704 (.splitQ 162304 (.splitA 7936 .leaf .leaf) (.splitA 7936 .leaf .leaf)) (.splitQ 162304 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8704 (.splitP 6144 (.splitQ 162304 .leaf .leaf) (.splitQ 162304 .leaf .leaf)) (.splitQ 162304 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))))
theorem outCapPass353 : outCapTree353.check outCapBox353=true := by
  decide +kernel
theorem outCapCert353 : outCapBox353.Certified :=
  outward_count_tree_sound outCapTree353 outCapPass353

def outCapBox354 : OutwardCountBox := ⟨0,8192,169984,200704,7168,10240⟩
def outCapTree354 : OutwardCountTree := (.splitQ 185344 (.splitP 4096 (.splitA 8704 (.splitQ 177664 (.splitA 7936 .leaf .leaf) (.splitA 7936 .leaf .leaf)) (.splitQ 177664 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8704 (.splitP 6144 (.splitQ 177664 .leaf .leaf) (.splitQ 177664 .leaf .leaf)) (.splitQ 177664 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitA 8704 (.splitP 2048 (.splitA 7936 .leaf .leaf) (.splitQ 193024 .leaf .leaf)) (.splitQ 193024 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8704 (.splitP 6144 (.splitQ 193024 .leaf .leaf) (.splitQ 193024 .leaf .leaf)) (.splitP 6144 (.splitQ 193024 .leaf .leaf) (.splitQ 193024 .leaf .leaf)))))
theorem outCapPass354 : outCapTree354.check outCapBox354=true := by
  decide +kernel
theorem outCapCert354 : outCapBox354.Certified :=
  outward_count_tree_sound outCapTree354 outCapPass354

def outCapBox357 : OutwardCountBox := ⟨0,8192,200704,231424,4096,7168⟩
def outCapTree357 : OutwardCountTree := (.splitA 5632 (.splitP 4096 (.splitA 4864 (.splitQ 216064 (.splitA 4480 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitP 2048 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))) (.splitQ 216064 (.splitP 2048 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 2048 .leaf .leaf))) (.splitQ 216064 (.splitA 4864 (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 6144 .leaf (.splitQ 208384 .leaf .leaf))) (.splitA 4864 (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitQ 216064 (.splitA 6400 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 6400 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 216064 (.splitP 6144 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)) (.splitP 6144 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)))))
theorem outCapPass357 : outCapTree357.check outCapBox357=true := by
  decide +kernel
theorem outCapCert357 : outCapBox357.Certified :=
  outward_count_tree_sound outCapTree357 outCapPass357

def outCapBox358 : OutwardCountBox := ⟨0,8192,231424,262144,4096,7168⟩
def outCapTree358 : OutwardCountTree := (.splitA 5632 (.splitP 4096 (.splitA 4864 (.splitQ 246784 (.splitP 2048 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitP 2048 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))) (.splitQ 246784 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 4864 (.splitQ 246784 (.splitP 6144 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitP 6144 .leaf .leaf)) (.splitQ 246784 (.splitP 6144 .leaf .leaf) (.splitP 6144 .leaf .leaf)))) (.splitP 4096 (.splitQ 246784 (.splitA 6400 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf)) (.splitA 6400 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitQ 246784 (.splitP 6144 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)) (.splitP 6144 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)))))
theorem outCapPass358 : outCapTree358.check outCapBox358=true := by
  decide +kernel
theorem outCapCert358 : outCapBox358.Certified :=
  outward_count_tree_sound outCapTree358 outCapPass358

def outCapBox360 : OutwardCountBox := ⟨0,8192,200704,231424,7168,10240⟩
def outCapTree360 : OutwardCountTree := (.splitP 4096 (.splitQ 216064 (.splitA 8704 (.splitP 2048 (.splitA 7936 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitQ 208384 (.splitP 2048 .leaf .leaf) (.splitP 2048 .leaf .leaf))) (.splitA 8704 (.splitP 2048 (.splitA 7936 .leaf .leaf) (.splitA 7936 .leaf .leaf)) (.splitP 2048 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)))) (.splitQ 216064 (.splitA 8704 (.splitP 6144 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf)) (.splitP 6144 (.splitQ 208384 .leaf .leaf) (.splitQ 208384 .leaf .leaf))) (.splitA 8704 (.splitP 6144 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)) (.splitP 6144 (.splitQ 223744 .leaf .leaf) (.splitQ 223744 .leaf .leaf)))))
theorem outCapPass360 : outCapTree360.check outCapBox360=true := by
  decide +kernel
theorem outCapCert360 : outCapBox360.Certified :=
  outward_count_tree_sound outCapTree360 outCapPass360

end SharpKL
