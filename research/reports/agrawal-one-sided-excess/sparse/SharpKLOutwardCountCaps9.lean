import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox227 : OutwardCountBox := ⟨0,3456,25856,47616,4096,6400⟩
def outCapTree227 : OutwardCountTree := (.splitQ 31232 .leaf (.splitA 5824 (.splitQ 43520 (.splitA 4528 .leaf (.splitQ 40448 (.splitP 2592 (.splitA 4848 .leaf (.splitQ 38144 .leaf .leaf)) .skip) (.splitA 5488 .leaf .leaf))) (.splitA 4960 .leaf (.splitA 5392 .leaf (.splitP 1728 .leaf .leaf)))) (.splitQ 39424 (.splitP 2592 (.splitQ 35328 .leaf (.splitQ 37376 .leaf .leaf)) .skip) (.splitQ 43520 (.splitQ 41472 (.splitP 2592 .leaf .skip) (.splitA 6112 .leaf .leaf)) (.splitA 6112 (.splitP 1728 .leaf .leaf) (.splitQ 45568 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)))))))
theorem outCapPass227 : outCapTree227.check outCapBox227=true := by
  decide +kernel
theorem outCapCert227 : outCapBox227.Certified :=
  outward_count_tree_sound outCapTree227 outCapPass227

def outCapBox228 : OutwardCountBox := ⟨0,3456,47616,55040,4096,6400⟩
def outCapTree228 : OutwardCountTree := (.splitA 5248 (.splitA 4672 (.splitQ 52992 .leaf .leaf) (.splitQ 51200 (.splitA 4960 .leaf .leaf) (.splitA 4960 .leaf (.splitP 1728 .leaf .leaf)))) (.splitA 5824 (.splitQ 51200 (.splitA 5536 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitA 5536 (.splitP 1728 .leaf .leaf) (.splitP 1728 (.splitQ 52992 .leaf .leaf) .leaf))) (.splitQ 51200 (.splitA 6112 (.splitP 1728 (.splitQ 49408 .leaf .leaf) .leaf) (.splitP 1728 (.splitQ 49408 .leaf .leaf) (.splitQ 49408 .leaf .leaf))) (.splitA 6112 (.splitP 1728 (.splitQ 52992 .leaf .leaf) (.splitQ 52992 .leaf .leaf)) (.splitP 1728 (.splitQ 52992 .leaf .leaf) (.splitQ 52992 .leaf .leaf))))))
theorem outCapPass228 : outCapTree228.check outCapBox228=true := by
  decide +kernel
theorem outCapCert228 : outCapBox228.Certified :=
  outward_count_tree_sound outCapTree228 outCapPass228

def outCapBox237 : OutwardCountBox := ⟨0,1936,16384,28416,6400,7696⟩
def outCapTree237 : OutwardCountTree := (.splitQ 19200 .leaf (.splitQ 26112 .leaf .leaf))
theorem outCapPass237 : outCapTree237.check outCapBox237=true := by
  decide +kernel
theorem outCapCert237 : outCapBox237.Certified :=
  outward_count_tree_sound outCapTree237 outCapPass237

def outCapBox240 : OutwardCountBox := ⟨0,1936,16384,23040,7696,11584⟩
def outCapTree240 : OutwardCountTree := (.splitP 1440 (.splitA 10608 (.splitA 8416 .leaf (.splitQ 21248 (.splitQ 19968 (.splitA 10048 .leaf (.splitQ 18944 .leaf .leaf)) (.splitA 10048 (.splitA 9632 .leaf .leaf) .leaf)) (.splitA 9504 (.splitA 9232 .leaf .leaf) (.splitA 10048 (.splitQ 22016 .leaf .leaf) (.splitQ 22016 .leaf (.splitA 10320 .leaf .leaf)))))) (.splitQ 19712 (.splitQ 18688 (.splitQ 17920 (.splitA 11328 .leaf .leaf) (.splitA 11088 .leaf .leaf)) (.splitA 11088 .leaf (.splitQ 19200 .leaf .leaf))) (.splitQ 21248 (.splitA 11088 (.splitQ 20480 .leaf .leaf) (.splitQ 20480 .leaf (.splitA 11328 .leaf .leaf))) (.splitA 11088 (.splitQ 22016 .leaf (.splitA 10848 .leaf .leaf)) (.splitQ 22016 (.splitA 11328 .leaf .leaf) (.splitQ 22528 .leaf .leaf)))))) .skip)
theorem outCapPass240 : outCapTree240.check outCapBox240=true := by
  decide +kernel
theorem outCapCert240 : outCapBox240.Certified :=
  outward_count_tree_sound outCapTree240 outCapPass240

def outCapBox241 : OutwardCountBox := ⟨0,1936,23040,25344,7696,11584⟩
def outCapTree241 : OutwardCountTree := (.splitA 9632 (.splitA 8656 .leaf (.splitA 9136 .leaf (.splitQ 24064 .leaf .leaf))) (.splitA 10608 (.splitA 10112 (.splitQ 24064 .leaf (.splitA 9872 .leaf .leaf)) (.splitQ 24064 (.splitA 10352 .leaf .leaf) (.splitA 10352 .leaf (.splitQ 24576 .leaf .leaf)))) (.splitA 11088 (.splitQ 24064 (.splitA 10848 .leaf .leaf) (.splitQ 24576 .leaf (.splitA 10848 .leaf .leaf))) (.splitQ 24064 (.splitA 11328 (.splitQ 23552 .leaf .leaf) (.splitQ 23552 .leaf .leaf)) (.splitQ 24576 (.splitA 11328 .leaf .leaf) (.splitA 11328 .leaf .leaf))))))
theorem outCapPass241 : outCapTree241.check outCapBox241=true := by
  decide +kernel
theorem outCapCert241 : outCapBox241.Certified :=
  outward_count_tree_sound outCapTree241 outCapPass241

def outCapBox242 : OutwardCountBox := ⟨0,1936,25344,28416,7696,11584⟩
def outCapTree242 : OutwardCountTree := (.splitA 9632 (.splitA 8656 (.splitA 8176 .leaf (.splitQ 26880 .leaf .leaf)) (.splitQ 26880 (.splitA 9136 .leaf (.splitQ 26112 .leaf .leaf)) (.splitA 9136 (.splitQ 27648 .leaf .leaf) (.splitQ 27648 .leaf .leaf)))) (.splitA 10608 (.splitQ 26880 (.splitA 10112 (.splitQ 26112 .leaf .leaf) (.splitQ 26112 (.splitA 10352 .leaf .leaf) (.splitA 10352 .leaf .leaf))) (.splitA 10112 (.splitQ 27648 .leaf (.splitA 9872 .leaf .leaf)) (.splitQ 27648 (.splitA 10352 .leaf .leaf) (.splitA 10352 .leaf .leaf)))) (.splitQ 26880 (.splitA 11088 (.splitQ 26112 (.splitA 10848 .leaf .leaf) (.splitA 10848 .leaf .leaf)) (.splitQ 26112 (.splitA 11328 .leaf .leaf) (.splitA 11328 .leaf .leaf))) (.splitA 11088 (.splitQ 27648 (.splitA 10848 .leaf .leaf) .leaf) (.splitQ 27648 (.splitA 11328 .leaf .leaf) .leaf)))))
theorem outCapPass242 : outCapTree242.check outCapBox242=true := by
  decide +kernel
theorem outCapCert242 : outCapBox242.Certified :=
  outward_count_tree_sound outCapTree242 outCapPass242

def outCapBox243 : OutwardCountBox := ⟨1936,2592,16384,28416,6400,11584⟩
def outCapTree243 : OutwardCountTree := .skip
theorem outCapPass243 : outCapTree243.check outCapBox243=true := by
  decide +kernel
theorem outCapCert243 : outCapBox243.Certified :=
  outward_count_tree_sound outCapTree243 outCapPass243

def outCapBox245 : OutwardCountBox := ⟨0,2592,28416,32512,6400,8992⟩
def outCapTree245 : OutwardCountTree := (.splitA 7696 (.splitA 7360 (.splitA 7120 (.splitQ 30464 .leaf .leaf) .leaf) (.splitQ 30464 .leaf .leaf)) (.splitA 8336 (.splitQ 30464 (.splitP 1936 (.splitA 8016 .leaf .leaf) .skip) (.splitA 8016 .leaf (.splitQ 31488 .leaf .leaf))) (.splitQ 30464 (.splitP 1936 (.splitA 8656 .leaf (.splitQ 29440 .leaf .leaf)) .skip) (.splitA 8656 (.splitQ 31488 .leaf .leaf) (.splitQ 31488 .leaf .leaf)))))
theorem outCapPass245 : outCapTree245.check outCapBox245=true := by
  decide +kernel
theorem outCapCert245 : outCapBox245.Certified :=
  outward_count_tree_sound outCapTree245 outCapPass245

def outCapBox246 : OutwardCountBox := ⟨0,2592,28416,32512,8992,11584⟩
def outCapTree246 : OutwardCountTree := (.splitA 10288 (.splitA 9632 (.splitQ 30464 (.splitP 1936 (.splitA 9312 (.splitQ 29440 .leaf .leaf) (.splitQ 29440 .leaf .leaf)) .skip) (.splitA 9312 (.splitQ 31488 .leaf .leaf) (.splitQ 31488 .leaf .leaf))) (.splitQ 30464 (.splitP 1936 (.splitQ 29440 (.splitA 9952 .leaf .leaf) (.splitA 9952 .leaf .leaf)) .skip) (.splitA 9952 (.splitQ 31488 .leaf .leaf) (.splitQ 31488 .leaf .leaf)))) (.splitQ 30464 (.splitP 1936 (.splitA 10928 (.splitQ 29440 (.splitA 10608 .leaf .leaf) (.splitA 10608 .leaf .leaf)) (.splitQ 29440 (.splitA 11248 .leaf .leaf) (.splitA 11248 .leaf .leaf))) .skip) (.splitA 10928 (.splitQ 31488 (.splitP 1936 (.splitA 10608 .leaf .leaf) .skip) (.splitA 10608 .leaf .leaf)) (.splitQ 31488 (.splitP 1936 (.splitA 11248 .leaf .leaf) .skip) (.splitA 11248 .leaf .leaf)))))
theorem outCapPass246 : outCapTree246.check outCapBox246=true := by
  decide +kernel
theorem outCapCert246 : outCapBox246.Certified :=
  outward_count_tree_sound outCapTree246 outCapPass246

def outCapBox250 : OutwardCountBox := ⟨0,1936,16384,20224,11584,13312⟩
def outCapTree250 : OutwardCountTree := (.splitP 1440 (.splitQ 18176 (.splitA 12448 (.splitQ 17152 (.splitP 1072 (.splitA 12016 .leaf .leaf) .skip) (.splitA 12016 .leaf (.splitQ 17664 .leaf .leaf))) (.splitQ 17152 (.splitP 1072 (.splitA 12880 (.splitQ 16896 .leaf .leaf) (.splitQ 16896 .leaf .leaf)) .skip) (.splitA 12880 (.splitQ 17664 .leaf .leaf) (.splitQ 17664 (.splitP 1072 (.splitA 13088 .leaf .leaf) .skip) (.splitA 13088 .leaf .leaf))))) (.splitA 12448 (.splitQ 19200 (.splitA 12016 (.splitQ 18688 .leaf .leaf) (.splitQ 18688 .leaf .leaf)) (.splitA 12016 (.splitQ 19712 .leaf .leaf) (.splitQ 19712 .leaf .leaf))) (.splitQ 19200 (.splitA 12880 (.splitQ 18688 .leaf (.splitA 12656 .leaf .leaf)) (.splitQ 18688 (.splitA 13088 .leaf .leaf) (.splitA 13088 .leaf .leaf))) (.splitA 12880 (.splitQ 19712 (.splitA 12656 .leaf .leaf) (.splitA 12656 .leaf .leaf)) (.splitQ 19712 (.splitA 13088 .leaf .leaf) (.splitA 13088 .leaf .leaf)))))) .skip)
theorem outCapPass250 : outCapTree250.check outCapBox250=true := by
  decide +kernel
theorem outCapCert250 : outCapBox250.Certified :=
  outward_count_tree_sound outCapTree250 outCapPass250

def outCapBox251 : OutwardCountBox := ⟨0,1936,20224,24320,11584,13312⟩
def outCapTree251 : OutwardCountTree := (.splitQ 22272 (.splitP 1440 (.splitA 12448 (.splitQ 21248 (.splitA 12016 (.splitQ 20736 .leaf .leaf) (.splitQ 20736 .leaf (.splitA 12224 .leaf .leaf))) (.splitA 12016 (.splitQ 21760 .leaf .leaf) (.splitQ 21760 (.splitA 12224 .leaf .leaf) .leaf))) (.splitQ 21248 (.splitA 12880 (.splitQ 20736 (.splitA 12656 .leaf .leaf) (.splitA 12656 .leaf .leaf)) (.splitQ 20736 (.splitA 13088 .leaf .leaf) (.splitA 13088 .leaf .leaf))) (.splitA 12880 (.splitQ 21760 (.splitA 12656 .leaf .leaf) .leaf) (.splitQ 21760 (.splitA 13088 .leaf .leaf) .leaf)))) .skip) (.splitA 12448 (.splitQ 23296 (.splitP 1440 (.splitA 12016 (.splitQ 22784 .leaf .leaf) (.splitQ 22784 .leaf .leaf)) .skip) (.splitA 12016 (.splitQ 23808 (.splitP 960 .leaf .leaf) .leaf) (.splitQ 23808 (.splitP 960 .leaf .leaf) .leaf))) (.splitQ 23296 (.splitP 1440 (.splitA 12880 (.splitQ 22784 .leaf .leaf) (.splitQ 22784 .leaf .leaf)) .skip) (.splitA 12880 (.splitQ 23808 .leaf .leaf) (.splitQ 23808 .leaf .leaf)))))
theorem outCapPass251 : outCapTree251.check outCapBox251=true := by
  decide +kernel
theorem outCapCert251 : outCapBox251.Certified :=
  outward_count_tree_sound outCapTree251 outCapPass251

def outCapBox252 : OutwardCountBox := ⟨1936,2592,16384,24320,11584,13312⟩
def outCapTree252 : OutwardCountTree := .skip
theorem outCapPass252 : outCapTree252.check outCapBox252=true := by
  decide +kernel
theorem outCapCert252 : outCapBox252.Certified :=
  outward_count_tree_sound outCapTree252 outCapPass252

end SharpKL
