import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox34 : OutwardCountBox := ⟨0,768,11264,11424,16160,16288⟩
def outCapTree34 : OutwardCountTree := (.splitQ 11344 (.splitP 192 (.splitA 16224 (.splitQ 11312 (.splitA 16192 .leaf .leaf) (.splitA 16192 .leaf .leaf)) (.splitQ 11312 (.splitA 16256 (.splitQ 11280 .leaf .leaf) (.splitQ 11280 .leaf (.splitA 16272 .leaf .leaf))) (.splitA 16256 .leaf (.splitA 16272 .leaf .leaf)))) (.splitA 16224 (.splitP 480 (.splitQ 11312 .leaf .leaf) .leaf) (.splitP 480 (.splitQ 11312 (.splitA 16256 .leaf .leaf) .leaf) .leaf))) (.splitP 192 (.splitA 16224 (.splitQ 11376 .leaf (.splitQ 11408 .leaf .leaf)) (.splitQ 11392 (.splitA 16256 (.splitQ 11376 .leaf .leaf) (.splitQ 11360 .leaf (.splitA 16272 .leaf .leaf))) (.splitA 16256 .leaf (.splitA 16272 .leaf .leaf)))) (.splitA 16224 (.splitP 480 (.splitQ 11376 .leaf .leaf) .leaf) (.splitP 480 (.splitQ 11392 (.splitP 256 .leaf .leaf) .leaf) .leaf))))
theorem outCapPass34 : outCapTree34.check outCapBox34=true := by
  decide +kernel
theorem outCapCert34 : outCapBox34.Certified :=
  outward_count_tree_sound outCapTree34 outCapPass34

def outCapBox38 : OutwardCountBox := ⟨0,384,11264,11344,16288,16336⟩
def outCapTree38 : OutwardCountTree := (.splitP 96 (.splitQ 11312 (.splitA 16304 (.splitQ 11280 .leaf .leaf) (.splitQ 11280 .leaf (.splitA 16320 .leaf (.splitP 64 (.splitQ 11296 (.splitP 48 .leaf .leaf) .leaf) .leaf)))) (.splitA 16304 .leaf (.splitA 16320 .leaf .leaf))) (.splitQ 11312 (.splitP 160 (.splitA 16304 .leaf .leaf) (.splitA 16304 .leaf (.splitQ 11280 .leaf .leaf))) (.splitA 16304 .leaf (.splitP 304 (.splitP 144 .leaf .leaf) .leaf))))
theorem outCapPass38 : outCapTree38.check outCapBox38=true := by
  decide +kernel
theorem outCapCert38 : outCapBox38.Certified :=
  outward_count_tree_sound outCapTree38 outCapPass38

def outCapBox41 : OutwardCountBox := ⟨0,96,11264,11312,16336,16384⟩
def outCapTree41 : OutwardCountTree := (.splitA 16352 (.splitQ 11280 .leaf (.splitP 64 (.splitQ 11296 (.splitP 32 .leaf .leaf) .leaf) .leaf)) (.splitQ 11280 (.splitA 16368 .leaf (.splitP 64 (.splitP 32 (.splitP 16 (.splitA 16376 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitA 16368 (.splitP 64 (.splitQ 11296 (.splitP 16 .leaf (.splitP 48 (.splitP 32 (.splitQ 11288 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf) (.splitP 64 (.splitQ 11296 (.splitP 32 (.splitP 16 (.splitQ 11288 .leaf (.splitQ 11292 .leaf .leaf)) (.splitQ 11288 .leaf .leaf)) (.splitQ 11288 .leaf .leaf)) .leaf) .leaf))))
theorem outCapPass41 : outCapTree41.check outCapBox41=true := by
  decide +kernel
theorem outCapCert41 : outCapBox41.Certified :=
  outward_count_tree_sound outCapTree41 outCapPass41

def outCapBox42 : OutwardCountBox := ⟨0,96,11312,11344,16336,16384⟩
def outCapTree42 : OutwardCountTree := (.splitA 16352 (.splitP 64 (.splitQ 11328 (.splitP 32 (.splitP 16 (.splitQ 11320 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.splitA 16368 (.splitP 64 (.splitQ 11328 (.splitP 48 (.splitP 32 (.splitP 16 (.splitQ 11320 .leaf .leaf) (.splitQ 11320 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.splitP 64 (.splitQ 11328 (.splitP 32 (.splitP 16 (.splitQ 11320 .leaf (.splitA 16376 .leaf .leaf)) (.splitQ 11320 .leaf .leaf)) (.splitA 16376 .leaf .leaf)) .leaf) .leaf)))
theorem outCapPass42 : outCapTree42.check outCapBox42=true := by
  decide +kernel
theorem outCapCert42 : outCapBox42.Certified :=
  outward_count_tree_sound outCapTree42 outCapPass42

def outCapBox43 : OutwardCountBox := ⟨96,384,11264,11344,16336,16384⟩
def outCapTree43 : OutwardCountTree := (.splitQ 11312 (.splitQ 11280 (.splitP 160 .leaf (.splitA 16352 .leaf .leaf)) (.splitA 16368 (.splitP 304 (.splitP 144 .leaf (.splitQ 11296 .leaf .leaf)) .leaf) (.splitP 304 (.splitP 240 (.splitP 128 .leaf (.splitQ 11296 .leaf .leaf)) .leaf) .leaf))) (.splitA 16368 (.splitP 304 (.splitP 240 (.splitQ 11328 .leaf .leaf) .leaf) .leaf) (.splitP 304 (.splitP 240 (.splitQ 11328 .leaf .leaf) .leaf) .leaf)))
theorem outCapPass43 : outCapTree43.check outCapBox43=true := by
  decide +kernel
theorem outCapCert43 : outCapBox43.Certified :=
  outward_count_tree_sound outCapTree43 outCapPass43

def outCapBox44 : OutwardCountBox := ⟨384,768,11264,11344,16288,16384⟩
def outCapTree44 : OutwardCountTree := (.splitP 672 (.splitA 16336 (.splitQ 11312 .leaf .leaf) (.splitQ 11312 .leaf .leaf)) .leaf)
theorem outCapPass44 : outCapTree44.check outCapBox44=true := by
  decide +kernel
theorem outCapCert44 : outCapBox44.Certified :=
  outward_count_tree_sound outCapTree44 outCapPass44

def outCapBox47 : OutwardCountBox := ⟨0,384,11344,11424,16288,16336⟩
def outCapTree47 : OutwardCountTree := (.splitP 192 (.splitQ 11392 (.splitA 16304 (.splitQ 11360 .leaf (.splitP 96 .leaf .leaf)) (.splitQ 11360 (.splitP 144 (.splitA 16320 .leaf .leaf) .leaf) (.splitP 144 (.splitA 16320 .leaf (.splitP 96 (.splitQ 11376 .leaf .leaf) .leaf)) .leaf))) (.splitA 16304 .leaf (.splitP 144 (.splitA 16320 .leaf (.splitA 16328 .leaf .leaf)) .leaf))) (.splitQ 11376 .leaf (.splitQ 11392 .leaf .leaf)))
theorem outCapPass47 : outCapTree47.check outCapBox47=true := by
  decide +kernel
theorem outCapCert47 : outCapBox47.Certified :=
  outward_count_tree_sound outCapTree47 outCapPass47

def outCapBox48 : OutwardCountBox := ⟨0,384,11344,11424,16336,16384⟩
def outCapTree48 : OutwardCountTree := (.splitP 96 (.splitQ 11392 (.splitA 16352 (.splitQ 11376 .leaf .leaf) (.splitQ 11360 (.splitA 16368 .leaf (.splitP 64 (.splitP 32 (.splitP 16 (.splitQ 11352 .leaf .leaf) .leaf) .leaf) .leaf)) (.splitA 16368 (.splitP 64 (.splitQ 11376 .leaf .leaf) .leaf) (.splitP 64 (.splitQ 11376 .leaf (.splitP 32 (.splitP 16 (.splitA 16376 .leaf .leaf) .leaf) .leaf)) .leaf)))) (.splitA 16352 (.splitP 64 (.splitQ 11408 .leaf .leaf) .leaf) (.splitA 16368 (.splitP 64 (.splitQ 11408 (.splitP 32 .leaf .leaf) .leaf) .leaf) (.splitP 64 (.splitQ 11408 (.splitP 16 .leaf (.splitP 32 (.splitA 16376 .leaf (.splitA 16380 .leaf .leaf)) (.splitQ 11400 .leaf .leaf))) .leaf) .leaf)))) (.splitQ 11392 (.splitP 160 (.splitQ 11360 .leaf (.splitA 16368 .leaf .leaf)) (.splitA 16352 (.splitQ 11376 .leaf .leaf) (.splitQ 11360 .leaf (.splitP 320 (.splitQ 11376 .leaf .leaf) .leaf)))) (.splitA 16368 (.splitP 160 .leaf (.splitA 16352 .leaf .leaf)) (.splitP 304 (.splitP 144 .leaf .leaf) .leaf))))
theorem outCapPass48 : outCapTree48.check outCapBox48=true := by
  decide +kernel
theorem outCapCert48 : outCapBox48.Certified :=
  outward_count_tree_sound outCapTree48 outCapPass48

def outCapBox49 : OutwardCountBox := ⟨384,768,11344,11424,16288,16384⟩
def outCapTree49 : OutwardCountTree := (.splitP 672 (.splitA 16336 (.splitQ 11376 .leaf .leaf) (.splitQ 11392 .leaf .leaf)) .leaf)
theorem outCapPass49 : outCapTree49.check outCapBox49=true := by
  decide +kernel
theorem outCapCert49 : outCapBox49.Certified :=
  outward_count_tree_sound outCapTree49 outCapPass49

def outCapBox52 : OutwardCountBox := ⟨0,768,11424,11584,16048,16160⟩
def outCapTree52 : OutwardCountTree := (.splitP 384 (.splitQ 11504 (.splitA 16096 (.splitP 192 .leaf .leaf) (.splitP 96 (.splitQ 11472 .leaf .leaf) (.splitQ 11472 .leaf .leaf))) (.splitP 192 (.splitA 16096 .leaf (.splitQ 11552 .leaf .leaf)) (.splitA 16096 .leaf .leaf))) (.splitQ 11504 (.splitP 672 .leaf .leaf) (.splitA 16096 .leaf .leaf)))
theorem outCapPass52 : outCapTree52.check outCapBox52=true := by
  decide +kernel
theorem outCapCert52 : outCapBox52.Certified :=
  outward_count_tree_sound outCapTree52 outCapPass52

def outCapBox53 : OutwardCountBox := ⟨0,768,11424,11584,16160,16288⟩
def outCapTree53 : OutwardCountTree := (.splitQ 11504 (.splitP 192 (.splitA 16224 (.splitQ 11456 (.splitA 16192 .leaf .leaf) (.splitQ 11488 .leaf .leaf)) (.splitQ 11456 (.splitA 16256 .leaf .leaf) (.splitA 16256 (.splitQ 11488 .leaf .leaf) (.splitQ 11472 .leaf (.splitA 16272 .leaf .leaf))))) (.splitA 16224 (.splitP 336 .leaf (.splitP 544 .leaf .leaf)) (.splitP 480 (.splitQ 11456 .leaf (.splitP 256 .leaf .leaf)) .leaf))) (.splitP 192 (.splitA 16224 (.splitQ 11536 (.splitA 16192 .leaf .leaf) (.splitP 96 .leaf .leaf)) (.splitQ 11536 (.splitA 16256 .leaf .leaf) (.splitQ 11568 (.splitA 16256 .leaf .leaf) (.splitA 16256 .leaf .leaf)))) (.splitA 16224 (.splitP 336 .leaf (.splitP 544 .leaf .leaf)) (.splitP 480 (.splitQ 11536 .leaf (.splitP 256 .leaf .leaf)) .leaf))))
theorem outCapPass53 : outCapTree53.check outCapBox53=true := by
  decide +kernel
theorem outCapCert53 : outCapBox53.Certified :=
  outward_count_tree_sound outCapTree53 outCapPass53

def outCapBox57 : OutwardCountBox := ⟨0,384,11424,11456,16288,16384⟩
def outCapTree57 : OutwardCountTree := (.splitA 16336 (.splitP 96 (.splitA 16304 .leaf (.splitA 16320 .leaf .leaf)) (.splitP 160 .leaf .leaf)) (.splitP 96 (.splitA 16352 (.splitP 64 (.splitA 16344 .leaf .leaf) .leaf) (.splitA 16368 .leaf (.splitP 64 (.splitQ 11440 (.splitP 32 (.splitP 16 (.splitQ 11432 .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) (.splitA 16368 (.splitP 304 (.splitP 240 (.splitQ 11440 .leaf .leaf) .leaf) .leaf) (.splitP 304 (.splitP 240 (.splitQ 11440 .leaf .leaf) .leaf) .leaf))))
theorem outCapPass57 : outCapTree57.check outCapBox57=true := by
  decide +kernel
theorem outCapCert57 : outCapBox57.Certified :=
  outward_count_tree_sound outCapTree57 outCapPass57

end SharpKL
