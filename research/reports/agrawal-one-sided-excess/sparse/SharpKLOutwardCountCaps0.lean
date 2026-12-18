import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox4 : OutwardCountBox := ⟨0,1024,11264,16384,0,4096⟩
def outCapTree4 : OutwardCountTree := .leaf
theorem outCapPass4 : outCapTree4.check outCapBox4=true := by
  decide +kernel
theorem outCapCert4 : outCapBox4.Certified :=
  outward_count_tree_sound outCapTree4 outCapPass4

def outCapBox6 : OutwardCountBox := ⟨0,1024,11264,16384,4096,7168⟩
def outCapTree6 : OutwardCountTree := .leaf
theorem outCapPass6 : outCapTree6.check outCapBox6=true := by
  decide +kernel
theorem outCapCert6 : outCapBox6.Certified :=
  outward_count_tree_sound outCapTree6 outCapPass6

def outCapBox8 : OutwardCountBox := ⟨0,1024,11264,16384,7168,9472⟩
def outCapTree8 : OutwardCountTree := .leaf
theorem outCapPass8 : outCapTree8.check outCapBox8=true := by
  decide +kernel
theorem outCapCert8 : outCapBox8.Certified :=
  outward_count_tree_sound outCapTree8 outCapPass8

def outCapBox10 : OutwardCountBox := ⟨0,1024,11264,16384,9472,11200⟩
def outCapTree10 : OutwardCountTree := .leaf
theorem outCapPass10 : outCapTree10.check outCapBox10=true := by
  decide +kernel
theorem outCapCert10 : outCapBox10.Certified :=
  outward_count_tree_sound outCapTree10 outCapPass10

def outCapBox14 : OutwardCountBox := ⟨0,1024,11264,15104,11200,12160⟩
def outCapTree14 : OutwardCountTree := .leaf
theorem outCapPass14 : outCapTree14.check outCapBox14=true := by
  decide +kernel
theorem outCapCert14 : outCapBox14.Certified :=
  outward_count_tree_sound outCapTree14 outCapPass14

def outCapBox17 : OutwardCountBox := ⟨0,1024,11264,13424,12160,15088⟩
def outCapTree17 : OutwardCountTree := (.splitA 14352 (.splitA 12704 .leaf (.splitQ 12880 (.splitQ 12464 (.splitP 768 (.splitA 13936 .leaf (.splitQ 11856 .leaf .leaf)) .skip) (.splitA 13936 (.splitA 13616 .leaf .leaf) .leaf)) (.splitA 13936 (.splitA 13616 .leaf .leaf) (.splitQ 13152 .leaf .leaf)))) (.splitQ 12336 (.splitP 768 (.splitQ 11792 (.splitA 14896 (.splitA 14752 .leaf .leaf) (.splitQ 11528 .leaf .leaf)) (.splitA 14720 (.splitQ 12064 .leaf .leaf) (.splitQ 12064 (.splitA 14992 .leaf .leaf) (.splitA 14896 .leaf .leaf)))) .skip) (.splitQ 12880 (.splitA 14720 (.splitQ 12608 .leaf (.splitA 14528 .leaf .leaf)) (.splitQ 12608 (.splitP 768 (.splitA 14896 .leaf (.splitQ 12464 .leaf .leaf)) .skip) (.splitA 14896 .leaf (.splitQ 12736 .leaf .leaf)))) (.splitA 14720 (.splitQ 13152 (.splitA 14528 .leaf .leaf) (.splitA 14528 .leaf .leaf)) (.splitQ 13152 (.splitA 14896 (.splitQ 13008 .leaf .leaf) (.splitQ 13008 .leaf .leaf)) (.splitA 14896 (.splitQ 13280 .leaf .leaf) (.splitQ 13280 .leaf (.splitP 512 .leaf .leaf))))))))
theorem outCapPass17 : outCapTree17.check outCapBox17=true := by
  decide +kernel
theorem outCapCert17 : outCapBox17.Certified :=
  outward_count_tree_sound outCapTree17 outCapPass17

def outCapBox18 : OutwardCountBox := ⟨0,1024,13424,14144,12160,15088⟩
def outCapTree18 : OutwardCountTree := (.splitA 13616 (.splitA 13248 (.splitA 12976 .leaf .leaf) .leaf) (.splitA 14352 (.splitA 13984 (.splitQ 13776 .leaf .leaf) (.splitQ 13776 (.splitA 14160 .leaf .leaf) (.splitA 14160 .leaf .leaf))) (.splitA 14720 (.splitQ 13776 (.splitQ 13600 (.splitA 14528 .leaf .leaf) (.splitA 14528 .leaf .leaf)) (.splitA 14528 (.splitQ 13952 .leaf .leaf) (.splitQ 13952 .leaf .leaf))) (.splitQ 13776 (.splitQ 13600 (.splitA 14896 .leaf (.splitP 512 .leaf .leaf)) (.splitA 14896 .leaf (.splitP 512 .leaf .leaf))) (.splitQ 13952 (.splitA 14896 .leaf (.splitP 512 .leaf .leaf)) (.splitA 14896 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)))))))
theorem outCapPass18 : outCapTree18.check outCapBox18=true := by
  decide +kernel
theorem outCapCert18 : outCapBox18.Certified :=
  outward_count_tree_sound outCapTree18 outCapPass18

def outCapBox19 : OutwardCountBox := ⟨0,1024,14144,15104,12160,15088⟩
def outCapTree19 : OutwardCountTree := (.splitA 13616 (.splitA 12880 (.splitQ 14624 .leaf .leaf) (.splitQ 14624 (.splitA 13248 .leaf .leaf) (.splitA 13248 .leaf .leaf))) (.splitA 14352 (.splitQ 14624 (.splitA 13984 (.splitQ 14384 .leaf .leaf) (.splitQ 14384 (.splitA 14160 .leaf .leaf) (.splitA 14160 .leaf .leaf))) (.splitA 13984 (.splitQ 14864 .leaf .leaf) (.splitQ 14864 (.splitA 14160 .leaf .leaf) (.splitA 14160 .leaf .leaf)))) (.splitQ 14624 (.splitA 14720 (.splitQ 14384 (.splitA 14528 .leaf (.splitP 512 .leaf .leaf)) (.splitA 14528 .leaf (.splitP 512 .leaf .leaf))) (.splitQ 14384 (.splitA 14896 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 14896 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)))) (.splitA 14720 (.splitQ 14864 (.splitA 14528 .leaf (.splitP 512 .leaf .leaf)) (.splitA 14528 .leaf (.splitP 512 .leaf .leaf))) (.splitQ 14864 (.splitA 14896 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 14896 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)))))))
theorem outCapPass19 : outCapTree19.check outCapBox19=true := by
  decide +kernel
theorem outCapCert19 : outCapBox19.Certified :=
  outward_count_tree_sound outCapTree19 outCapPass19

def outCapBox20 : OutwardCountBox := ⟨0,1024,15104,16384,11200,15088⟩
def outCapTree20 : OutwardCountTree := (.splitA 13136 (.splitA 12160 (.splitA 11920 .leaf .leaf) (.splitA 12640 (.splitQ 15744 .leaf .leaf) (.splitQ 15744 .leaf (.splitA 12880 .leaf .leaf)))) (.splitA 14112 (.splitQ 15744 (.splitA 13616 (.splitQ 15424 .leaf .leaf) (.splitQ 15424 (.splitA 13856 .leaf .leaf) (.splitA 13856 .leaf .leaf))) (.splitA 13616 (.splitQ 16064 .leaf (.splitA 13376 .leaf .leaf)) (.splitQ 16064 (.splitA 13856 .leaf .leaf) (.splitA 13856 .leaf .leaf)))) (.splitQ 15744 (.splitA 14592 (.splitQ 15424 (.splitA 14352 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 14352 .leaf (.splitP 512 .leaf .leaf))) (.splitQ 15424 (.splitA 14832 (.splitP 512 .leaf .leaf) (.splitP 512 (.splitQ 15264 .leaf .leaf) .leaf)) (.splitA 14832 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)))) (.splitA 14592 (.splitQ 16064 (.splitA 14352 .leaf (.splitP 512 .leaf .leaf)) (.splitA 14352 .leaf .leaf)) (.splitQ 16064 (.splitA 14832 (.splitP 512 .leaf .leaf) (.splitP 512 .leaf .leaf)) (.splitA 14832 .leaf (.splitP 512 .leaf .leaf)))))))
theorem outCapPass20 : outCapTree20.check outCapBox20=true := by
  decide +kernel
theorem outCapCert20 : outCapBox20.Certified :=
  outward_count_tree_sound outCapTree20 outCapPass20

def outCapBox26 : OutwardCountBox := ⟨0,768,11264,11904,15088,15728⟩
def outCapTree26 : OutwardCountTree := (.splitQ 11584 (.splitA 15408 (.splitQ 11424 .leaf .leaf) (.splitQ 11424 (.splitA 15568 .leaf (.splitQ 11344 .leaf .leaf)) (.splitA 15568 .leaf (.splitP 384 .leaf .leaf)))) (.splitA 15408 (.splitQ 11744 .leaf (.splitA 15248 .leaf .leaf)) (.splitQ 11744 (.splitA 15568 .leaf (.splitP 384 (.splitQ 11664 .leaf .leaf) .leaf)) (.splitA 15568 (.splitP 384 .leaf .leaf) (.splitP 384 (.splitQ 11824 .leaf .leaf) .leaf)))))
theorem outCapPass26 : outCapTree26.check outCapBox26=true := by
  decide +kernel
theorem outCapCert26 : outCapBox26.Certified :=
  outward_count_tree_sound outCapTree26 outCapPass26

def outCapBox29 : OutwardCountBox := ⟨0,768,11264,11584,15728,16048⟩
def outCapTree29 : OutwardCountTree := (.splitQ 11424 (.splitA 15888 (.splitP 384 (.splitQ 11344 .leaf .leaf) (.splitQ 11344 .leaf .leaf)) (.splitP 192 (.splitQ 11344 (.splitA 16000 .leaf .leaf) (.splitA 16000 .leaf .leaf)) (.splitQ 11344 (.splitA 16000 .leaf .leaf) (.splitA 15968 .leaf .leaf)))) (.splitA 15888 (.splitP 384 (.splitQ 11504 .leaf (.splitA 15808 .leaf .leaf)) (.splitA 15840 .leaf .leaf)) (.splitQ 11504 (.splitP 192 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf (.splitP 480 .leaf .leaf))) (.splitP 192 (.splitA 15968 .leaf .leaf) (.splitA 15968 .leaf (.splitP 480 .leaf .leaf))))))
theorem outCapPass29 : outCapTree29.check outCapBox29=true := by
  decide +kernel
theorem outCapCert29 : outCapBox29.Certified :=
  outward_count_tree_sound outCapTree29 outCapPass29

def outCapBox33 : OutwardCountBox := ⟨0,768,11264,11424,16048,16160⟩
def outCapTree33 : OutwardCountTree := (.splitP 384 (.splitQ 11344 (.splitA 16128 (.splitQ 11312 (.splitP 96 .leaf .leaf) (.splitP 192 .leaf .leaf)) (.splitP 288 (.splitQ 11312 .leaf .leaf) .leaf)) (.splitA 16096 (.splitP 96 .leaf .leaf) (.splitP 96 .leaf (.splitQ 11392 .leaf .leaf)))) (.splitQ 11344 (.splitP 576 .leaf .leaf) (.splitP 672 .leaf .leaf)))
theorem outCapPass33 : outCapTree33.check outCapBox33=true := by
  decide +kernel
theorem outCapCert33 : outCapBox33.Certified :=
  outward_count_tree_sound outCapTree33 outCapPass33

end SharpKL
