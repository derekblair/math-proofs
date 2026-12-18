import SharpKLOutwardCountTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outCapBox253 : OutwardCountBox := ⟨0,2592,24320,32512,11584,13312⟩
def outCapTree253 : OutwardCountTree := (.splitQ 28416 (.splitP 1936 (.splitQ 26368 (.splitA 12448 (.splitQ 25344 (.splitA 12016 (.splitP 960 .leaf .leaf) (.splitP 960 .leaf .leaf)) (.splitA 12016 (.splitP 960 .leaf .leaf) (.splitP 960 .leaf .leaf))) (.splitQ 25344 (.splitA 12880 (.splitP 960 .leaf .leaf) (.splitQ 24832 .leaf .leaf)) (.splitA 12880 .leaf .leaf))) (.splitA 12448 (.splitQ 27392 (.splitA 12016 (.splitP 960 .leaf .leaf) .leaf) (.splitA 12016 .leaf .leaf)) (.splitQ 27392 (.splitA 12880 .leaf .leaf) (.splitA 12880 .leaf .leaf)))) .skip) (.splitA 12448 (.splitQ 30464 (.splitP 1936 (.splitA 12016 (.splitQ 29440 .leaf .leaf) (.splitQ 29440 .leaf .leaf)) .skip) (.splitA 12016 (.splitQ 31488 .leaf .leaf) (.splitQ 31488 .leaf .leaf))) (.splitQ 30464 (.splitP 1936 (.splitQ 29440 (.splitA 12880 .leaf .leaf) (.splitA 12880 .leaf .leaf)) .skip) (.splitQ 31488 (.splitP 1936 .leaf .skip) (.splitA 12880 .leaf .leaf)))))
theorem outCapPass253 : outCapTree253.check outCapBox253=true := by
  decide +kernel
theorem outCapCert253 : outCapBox253.Certified :=
  outward_count_tree_sound outCapTree253 outCapPass253

def outCapBox255 : OutwardCountBox := ⟨0,2592,32512,37888,6400,9856⟩
def outCapTree255 : OutwardCountTree := (.splitA 8128 (.splitA 7264 (.splitQ 35072 (.splitA 6832 .leaf .leaf) (.splitA 6832 .leaf (.splitQ 36352 .leaf .leaf))) (.splitQ 35072 (.splitA 7696 (.splitQ 33792 .leaf .leaf) (.splitQ 33792 .leaf .leaf)) (.splitA 7696 (.splitQ 36352 .leaf (.splitP 1296 .leaf .leaf)) (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))))) (.splitA 8992 (.splitQ 35072 (.splitA 8560 (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) (.splitA 8560 (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)))) (.splitQ 35072 (.splitA 9424 (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) (.splitA 9424 (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))))))
theorem outCapPass255 : outCapTree255.check outCapBox255=true := by
  decide +kernel
theorem outCapCert255 : outCapBox255.Certified :=
  outward_count_tree_sound outCapTree255 outCapPass255

def outCapBox256 : OutwardCountBox := ⟨0,2592,32512,37888,9856,13312⟩
def outCapTree256 : OutwardCountTree := (.splitA 11584 (.splitA 10720 (.splitQ 35072 (.splitA 10288 (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 33792 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) (.splitA 10288 (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 36352 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)))) (.splitQ 35072 (.splitQ 33792 (.splitA 11152 (.splitP 1296 .leaf .leaf) .leaf) (.splitA 11152 .leaf .leaf)) (.splitQ 36352 (.splitA 11152 .leaf .leaf) (.splitA 11152 .leaf .leaf)))) (.splitQ 35072 (.splitA 12448 (.splitQ 33792 (.splitA 12016 .leaf .leaf) (.splitA 12016 .leaf .leaf)) (.splitQ 33792 (.splitA 12880 .leaf .leaf) .leaf)) (.splitA 12448 (.splitQ 36352 (.splitA 12016 .leaf .leaf) (.splitA 12016 .leaf .leaf)) (.splitQ 36352 .leaf .leaf))))
theorem outCapPass256 : outCapTree256.check outCapBox256=true := by
  decide +kernel
theorem outCapCert256 : outCapBox256.Certified :=
  outward_count_tree_sound outCapTree256 outCapPass256

def outCapBox257 : OutwardCountBox := ⟨2592,3456,16384,37888,6400,13312⟩
def outCapTree257 : OutwardCountTree := .skip
theorem outCapPass257 : outCapTree257.check outCapBox257=true := by
  decide +kernel
theorem outCapCert257 : outCapBox257.Certified :=
  outward_count_tree_sound outCapTree257 outCapPass257

def outCapBox260 : OutwardCountBox := ⟨0,3456,37888,45312,6400,8128⟩
def outCapTree260 : OutwardCountTree := (.splitA 7264 (.splitQ 41472 (.splitP 2592 (.splitA 6832 (.splitQ 39680 .leaf .leaf) (.splitQ 39680 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) .skip) (.splitA 6832 (.splitQ 43264 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitQ 43264 (.splitP 1728 .leaf .leaf) (.splitP 1728 (.splitA 7040 .leaf .leaf) .leaf)))) (.splitQ 41472 (.splitP 2592 (.splitA 7696 (.splitQ 39680 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 39680 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) .skip) (.splitA 7696 (.splitQ 43264 (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf)) (.splitQ 43264 (.splitP 1728 (.splitA 7904 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7904 .leaf .leaf) .leaf)))))
theorem outCapPass260 : outCapTree260.check outCapBox260=true := by
  decide +kernel
theorem outCapCert260 : outCapBox260.Certified :=
  outward_count_tree_sound outCapTree260 outCapPass260

def outCapBox261 : OutwardCountBox := ⟨0,3456,37888,45312,8128,9856⟩
def outCapTree261 : OutwardCountTree := (.splitA 8992 (.splitQ 41472 (.splitP 2592 (.splitA 8560 (.splitQ 39680 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitQ 39680 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) .skip) (.splitA 8560 (.splitQ 43264 (.splitP 1728 (.splitA 8336 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 8336 .leaf .leaf) .leaf)) (.splitQ 43264 (.splitP 1728 (.splitA 8768 .leaf .leaf) .leaf) (.splitP 1728 (.splitQ 44288 .leaf .leaf) .leaf)))) (.splitQ 41472 (.splitP 2592 (.splitQ 39680 (.splitA 9424 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitA 9424 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf))) .skip) (.splitQ 43264 (.splitA 9424 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitA 9424 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)))))
theorem outCapPass261 : outCapTree261.check outCapBox261=true := by
  decide +kernel
theorem outCapCert261 : outCapBox261.Certified :=
  outward_count_tree_sound outCapTree261 outCapPass261

def outCapBox262 : OutwardCountBox := ⟨0,3456,37888,45312,9856,13312⟩
def outCapTree262 : OutwardCountTree := (.splitA 11584 (.splitQ 41472 (.splitP 2592 (.splitA 10720 (.splitQ 39680 (.splitA 10288 (.splitP 1296 .leaf .leaf) (.splitP 1296 .leaf .leaf)) (.splitA 10288 (.splitP 1296 .leaf .leaf) .leaf)) (.splitQ 39680 (.splitA 11152 .leaf .leaf) (.splitA 11152 .leaf .leaf))) .skip) (.splitA 10720 (.splitQ 43264 (.splitA 10288 (.splitP 1728 .leaf .leaf) .leaf) (.splitA 10288 (.splitP 1728 .leaf .leaf) .leaf)) (.splitQ 43264 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)))) (.splitQ 41472 (.splitP 2592 (.splitA 12448 (.splitQ 39680 (.splitA 12016 .leaf .leaf) .leaf) (.splitQ 39680 .leaf .leaf)) .skip) (.splitA 12448 (.splitQ 43264 .leaf .leaf) (.splitQ 43264 .leaf .leaf))))
theorem outCapPass262 : outCapTree262.check outCapBox262=true := by
  decide +kernel
theorem outCapCert262 : outCapBox262.Certified :=
  outward_count_tree_sound outCapTree262 outCapPass262

def outCapBox266 : OutwardCountBox := ⟨0,3456,45312,55040,6400,7264⟩
def outCapTree266 : OutwardCountTree := (.splitQ 50176 (.splitA 6832 (.splitQ 47616 (.splitP 1728 (.splitA 6608 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 6608 .leaf .leaf) (.splitA 6608 .leaf .leaf))) (.splitQ 47616 (.splitP 1728 (.splitA 7040 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7040 .leaf .leaf) (.splitA 7040 .leaf .leaf)))) (.splitA 6832 (.splitQ 52480 (.splitP 1728 (.splitA 6608 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 6608 .leaf .leaf) (.splitA 6608 .leaf .leaf))) (.splitQ 52480 (.splitP 1728 (.splitA 7040 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7040 .leaf .leaf) .leaf))))
theorem outCapPass266 : outCapTree266.check outCapBox266=true := by
  decide +kernel
theorem outCapCert266 : outCapBox266.Certified :=
  outward_count_tree_sound outCapTree266 outCapPass266

def outCapBox267 : OutwardCountBox := ⟨0,3456,45312,55040,7264,8128⟩
def outCapTree267 : OutwardCountTree := (.splitQ 50176 (.splitA 7696 (.splitQ 47616 (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf)) (.splitQ 47616 (.splitP 1728 (.splitA 7904 .leaf .leaf) .leaf) (.splitP 1728 (.splitQ 48896 .leaf .leaf) .leaf))) (.splitA 7696 (.splitQ 52480 (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 7472 .leaf .leaf) .leaf)) (.splitQ 52480 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf))))
theorem outCapPass267 : outCapTree267.check outCapBox267=true := by
  decide +kernel
theorem outCapCert267 : outCapBox267.Certified :=
  outward_count_tree_sound outCapTree267 outCapPass267

def outCapBox268 : OutwardCountBox := ⟨0,3456,45312,55040,8128,9856⟩
def outCapTree268 : OutwardCountTree := (.splitQ 50176 (.splitA 8992 (.splitQ 47616 (.splitA 8560 (.splitP 1728 (.splitQ 46336 .leaf .leaf) .leaf) (.splitP 1728 .leaf .leaf)) (.splitA 8560 (.splitP 1728 (.splitQ 48896 .leaf .leaf) .leaf) (.splitP 1728 .leaf .leaf))) (.splitQ 47616 (.splitA 9424 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitA 9424 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)))) (.splitA 8992 (.splitQ 52480 (.splitA 8560 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitA 8560 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf))) (.splitQ 52480 (.splitP 1728 (.splitA 9424 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 9424 .leaf .leaf) .leaf))))
theorem outCapPass268 : outCapTree268.check outCapBox268=true := by
  decide +kernel
theorem outCapCert268 : outCapBox268.Certified :=
  outward_count_tree_sound outCapTree268 outCapPass268

def outCapBox269 : OutwardCountBox := ⟨0,3456,45312,55040,9856,13312⟩
def outCapTree269 : OutwardCountTree := (.splitA 11584 (.splitQ 50176 (.splitA 10720 (.splitQ 47616 (.splitP 1728 (.splitA 10288 .leaf .leaf) .leaf) (.splitP 1728 (.splitA 10288 .leaf .leaf) .leaf)) (.splitQ 47616 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf))) (.splitA 10720 (.splitQ 52480 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)) (.splitQ 52480 (.splitP 1728 .leaf .leaf) (.splitP 1728 .leaf .leaf)))) (.splitQ 50176 (.splitQ 47616 (.splitA 12448 (.splitP 1728 .leaf .leaf) .leaf) (.splitA 12448 .leaf .leaf)) (.splitQ 52480 (.splitA 12448 .leaf .leaf) (.splitA 12448 .leaf .leaf))))
theorem outCapPass269 : outCapTree269.check outCapBox269=true := by
  decide +kernel
theorem outCapCert269 : outCapBox269.Certified :=
  outward_count_tree_sound outCapTree269 outCapPass269

def outCapBox277 : OutwardCountBox := ⟨0,1296,16384,18688,13312,14848⟩
def outCapTree277 : OutwardCountTree := (.splitQ 17408 (.splitA 14080 (.splitQ 16896 (.splitA 13696 (.splitA 13504 .leaf .leaf) (.splitA 13888 .leaf .leaf)) (.splitA 13696 (.splitQ 17152 .leaf .leaf) (.splitA 13888 .leaf .leaf))) (.splitQ 16896 (.splitA 14464 (.splitA 14272 (.splitQ 16640 .leaf .leaf) (.splitQ 16640 .leaf .leaf)) (.splitA 14656 (.splitQ 16640 .leaf .leaf) (.splitQ 16640 .leaf .leaf))) (.splitA 14464 (.splitA 14272 .leaf .leaf) (.splitA 14656 (.splitQ 17152 .leaf .leaf) .leaf)))) (.splitA 14080 (.splitQ 17920 (.splitA 13696 (.splitA 13504 .leaf .leaf) (.splitA 13888 .leaf .leaf)) (.splitA 13696 (.splitQ 18176 .leaf (.splitA 13504 .leaf .leaf)) (.splitQ 18176 .leaf (.splitA 13888 .leaf .leaf)))) (.splitQ 17920 (.splitA 14464 (.splitQ 17664 .leaf .leaf) (.splitQ 17664 .leaf .leaf)) (.splitA 14464 (.splitQ 18176 .leaf (.splitA 14272 .leaf .leaf)) (.splitQ 18176 .leaf (.splitA 14656 .leaf .leaf))))))
theorem outCapPass277 : outCapTree277.check outCapBox277=true := by
  decide +kernel
theorem outCapCert277 : outCapBox277.Certified :=
  outward_count_tree_sound outCapTree277 outCapPass277

end SharpKL
