import SharpKLInwardFinite33to64Join3

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite33to64Cert655 : (⟨49,64,216172782113783808,468374361246531584,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,468374361246531584,71680,131072⟩) (m:=378302368699121664) InwardFinite33to64Cert656 InwardFinite33to64Cert659

theorem InwardFinite33to64Cert663 : (⟨49,64,468374361246531584,540431955284459520,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,468374361246531584,540431955284459520,71680,131072⟩) (m:=100352) InwardFinite33to64Cert664 InwardFinite33to64Cert665

theorem InwardFinite33to64Cert662 : (⟨49,64,468374361246531584,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,468374361246531584,576460752303423488,71680,131072⟩) (m:=540431955284459520) InwardFinite33to64Cert663 InwardFinite33to64Cert666

theorem InwardFinite33to64Cert654 : (⟨49,64,216172782113783808,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,576460752303423488,71680,131072⟩) (m:=468374361246531584) InwardFinite33to64Cert655 InwardFinite33to64Cert662

theorem InwardFinite33to64Cert650 : (⟨49,64,10696049115004928,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,10696049115004928,576460752303423488,71680,131072⟩) (m:=216172782113783808) InwardFinite33to64Cert651 InwardFinite33to64Cert654

theorem InwardFinite33to64Cert648 : (⟨49,64,60129542144,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,60129542144,576460752303423488,71680,131072⟩) (m:=10696049115004928) InwardFinite33to64Cert649 InwardFinite33to64Cert650

theorem InwardFinite33to64Cert646 : (⟨49,64,285212672,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,285212672,576460752303423488,71680,131072⟩) (m:=60129542144) InwardFinite33to64Cert647 InwardFinite33to64Cert648

theorem InwardFinite33to64Cert644 : (⟨49,64,229376,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,229376,576460752303423488,71680,131072⟩) (m:=285212672) InwardFinite33to64Cert645 InwardFinite33to64Cert646

theorem InwardFinite33to64Cert642 : (⟨49,64,16,576460752303423488,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,16,576460752303423488,71680,131072⟩) (m:=229376) InwardFinite33to64Cert643 InwardFinite33to64Cert644

theorem InwardFinite33to64Cert618 : (⟨49,64,16,576460752303423488,39936,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,16,576460752303423488,39936,131072⟩) (m:=71680) InwardFinite33to64Cert619 InwardFinite33to64Cert642

theorem InwardFinite33to64Cert540 : (⟨49,64,16,576460752303423488,12032,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,16,576460752303423488,12032,131072⟩) (m:=39936) InwardFinite33to64Cert541 InwardFinite33to64Cert618

theorem InwardFinite33to64Cert368 : (⟨49,64,16,576460752303423488,0,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,16,576460752303423488,0,131072⟩) (m:=12032) InwardFinite33to64Cert369 InwardFinite33to64Cert540

theorem InwardFinite33to64Cert0 : (⟨33,64,16,576460752303423488,0,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨33,64,16,576460752303423488,0,131072⟩) (m:=48) InwardFinite33to64Cert1 InwardFinite33to64Cert368

end SharpKL
