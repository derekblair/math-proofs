import WheelCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace EGWheel.Center5
open EGWheel
private theorem block00 : ((words 3).all fun w => cert 5 (0::0::w)) = true :=
  check_mapped_sound (codes := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]) (by decide)
private theorem block01 : ((words 3).all fun w => cert 5 (0::1::w)) = true :=
  check_mapped_sound (codes := [
    18, 12, 18, 18, 4, 4, 4, 4, 20, 36, 66, 66, 34, 36, 66, 66, 4, 4, 4, 4, 20, 66, 66, 66, 34, 66, 19, 66, 34, 66, 66, 0,
    20, 28, 66, 66, 28, 66, 19, 66, 11, 11, 11, 11, 34, 66, 66, 66, 26, 28, 66, 66, 28, 66, 66, 0, 34, 66, 66, 66, 34, 0, 66, 0
  ]) (by decide)
private theorem block02 : ((words 3).all fun w => cert 5 (0::2::w)) = true :=
  check_mapped_sound (codes := [
    4, 4, 4, 4, 34, 20, 66, 66, 20, 66, 66, 66, 34, 66, 66, 66, 26, 20, 66, 66, 20, 66, 66, 66, 11, 11, 11, 11, 34, 66, 66, 66,
    20, 66, 66, 66, 11, 11, 11, 11, 34, 19, 66, 66, 34, 66, 66, 66, 26, 66, 66, 66, 34, 66, 66, 66, 34, 66, 66, 66, 34, 66, 66, 0
  ]) (by decide)
private theorem block03 : ((words 3).all fun w => cert 5 (0::3::w)) = true :=
  check_mapped_sound (codes := [
    18, 18, 18, 18, 34, 20, 66, 66, 20, 66, 66, 66, 34, 66, 66, 66, 26, 20, 66, 66, 20, 66, 66, 0, 34, 66, 19, 66, 34, 0, 66, 0,
    20, 66, 66, 66, 34, 66, 19, 66, 34, 19, 66, 66, 34, 66, 66, 0, 26, 66, 66, 66, 34, 0, 66, 0, 34, 66, 66, 0, 34, 0, 0, 0
  ]) (by decide)
private theorem block10 : ((words 3).all fun w => cert 5 (1::0::w)) = true :=
  check_mapped_sound (codes := [
    10, 10, 10, 10, 4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 12, 67, 67, 67, 36, 67, 19, 67, 36, 67, 67, 0,
    12, 28, 67, 67, 28, 67, 19, 67, 67, 19, 27, 67, 67, 67, 67, 67, 26, 28, 67, 67, 28, 67, 67, 0, 67, 67, 27, 67, 67, 0, 67, 0
  ]) (by decide)
private theorem block11 : ((words 3).all fun w => cert 5 (1::1::w)) = true :=
  check_mapped_sound (codes := [
    4, 4, 4, 4, 12, 69, 69, 69, 36, 69, 27, 69, 36, 69, 69, 0, 12, 73, 73, 73, 81, 0, 86, 0, 76, 76, 19, 0, 81, 0, 0, 0,
    26, 73, 73, 73, 78, 78, 19, 0, 11, 11, 11, 0, 81, 0, 0, 0, 26, 73, 73, 0, 81, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
private theorem block12 : ((words 3).all fun w => cert 5 (1::2::w)) = true :=
  check_mapped_sound (codes := [
    12, 18, 18, 18, 20, 69, 35, 69, 69, 69, 27, 69, 69, 69, 35, 69, 20, 73, 35, 73, 76, 76, 35, 0, 11, 11, 11, 0, 81, 0, 0, 0,
    3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 0, 26, 73, 35, 73, 76, 0, 0, 0, 81, 0, 27, 0, 81, 0, 0, 0
  ]) (by decide)
private theorem block13 : ((words 3).all fun w => cert 5 (1::3::w)) = true :=
  check_mapped_sound (codes := [
    18, 18, 18, 18, 20, 69, 69, 0, 69, 69, 27, 69, 69, 0, 69, 0, 20, 73, 73, 0, 81, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0,
    26, 73, 73, 73, 78, 0, 0, 0, 81, 0, 27, 0, 81, 0, 0, 0, 26, 0, 73, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
private theorem block20 : ((words 3).all fun w => cert 5 (2::0::w)) = true :=
  check_mapped_sound (codes := [
    4, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 26, 12, 67, 67, 12, 67, 27, 67, 67, 27, 19, 67, 67, 67, 67, 67,
    12, 67, 67, 67, 67, 67, 19, 67, 67, 19, 67, 67, 67, 67, 67, 67, 26, 67, 67, 67, 67, 67, 27, 67, 67, 27, 67, 67, 67, 67, 67, 0
  ]) (by decide)
private theorem block21 : ((words 3).all fun w => cert 5 (2::1::w)) = true :=
  check_mapped_sound (codes := [
    18, 12, 18, 18, 12, 69, 27, 69, 69, 27, 35, 69, 69, 69, 35, 69, 12, 73, 35, 73, 76, 76, 27, 0, 81, 27, 19, 0, 81, 0, 0, 0,
    3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 0, 26, 73, 35, 73, 76, 0, 0, 0, 81, 0, 35, 0, 81, 0, 0, 0
  ]) (by decide)
private theorem block22 : ((words 3).all fun w => cert 5 (2::2::w)) = true :=
  check_mapped_sound (codes := [
    12, 18, 18, 18, 69, 35, 27, 69, 69, 27, 69, 69, 69, 35, 69, 69, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 0, 3, 0,
    26, 35, 72, 72, 11, 11, 11, 11, 72, 19, 72, 72, 72, 35, 72, 0, 26, 35, 73, 73, 81, 0, 27, 0, 81, 27, 84, 0, 81, 0, 0, 0
  ]) (by decide)
private theorem block23 : ((words 3).all fun w => cert 5 (2::3::w)) = true :=
  check_mapped_sound (codes := [
    18, 18, 18, 18, 69, 69, 27, 69, 69, 27, 69, 69, 69, 69, 69, 0, 26, 73, 73, 73, 78, 0, 0, 0, 81, 0, 19, 0, 81, 0, 0, 0,
    26, 73, 73, 73, 81, 0, 19, 0, 81, 19, 90, 0, 81, 0, 0, 0, 26, 73, 73, 0, 81, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
private theorem block30 : ((words 3).all fun w => cert 5 (3::0::w)) = true :=
  check_mapped_sound (codes := [
    10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 26, 12, 67, 67, 12, 67, 67, 0, 67, 67, 19, 67, 67, 0, 67, 0,
    12, 67, 67, 67, 67, 67, 19, 67, 67, 19, 67, 67, 67, 67, 67, 0, 26, 67, 67, 67, 67, 0, 67, 0, 67, 67, 67, 0, 67, 0, 0, 0
  ]) (by decide)
private theorem block31 : ((words 3).all fun w => cert 5 (3::1::w)) = true :=
  check_mapped_sound (codes := [
    18, 12, 18, 18, 12, 69, 69, 0, 69, 69, 69, 69, 69, 0, 69, 0, 12, 73, 73, 0, 81, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0,
    26, 73, 73, 73, 81, 0, 0, 0, 11, 0, 11, 0, 81, 0, 0, 0, 26, 0, 73, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
private theorem block32 : ((words 3).all fun w => cert 5 (3::2::w)) = true :=
  check_mapped_sound (codes := [
    12, 18, 18, 18, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 0, 26, 73, 73, 73, 81, 0, 0, 0, 11, 0, 11, 0, 81, 0, 0, 0,
    26, 73, 73, 73, 11, 0, 11, 0, 79, 19, 79, 0, 81, 0, 0, 0, 26, 73, 73, 0, 81, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
private theorem block33 : ((words 3).all fun w => cert 5 (3::3::w)) = true :=
  check_mapped_sound (codes := [
    18, 18, 18, 18, 69, 0, 69, 0, 69, 69, 69, 0, 69, 0, 0, 0, 26, 0, 73, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0,
    26, 73, 73, 0, 81, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]) (by decide)
theorem chunks (a b : Label) : ((words 3).all fun w => cert 5 (a::b::w)) = true := by
  rcases everyLabel a with rfl | rfl | rfl | rfl <;>
    rcases everyLabel b with rfl | rfl | rfl | rfl
  · exact block00
  · exact block01
  · exact block02
  · exact block03
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block30
  · exact block31
  · exact block32
  · exact block33

theorem chargeBound (w : Word) (hlen : w.length = 5)
    (hrim : noForbiddenRim w) (hcenter : noForbiddenCentral w) :
    charge 5 w ≤ -6 := by
  exact sound (coveredLength chunks hlen) ((rimBad_iff w).mpr hrim)
    ((centralBad_iff w).mpr hcenter)

#print axioms chargeBound
end EGWheel.Center5
