import HasseGuidePlace

/-! Read the concrete branches of each instruction from the paired
program. The two copy labels differ from the counter test even
when the copy has length one. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace Place
variable {X Y Z T S : Reg}

theorem copy_site (s : Place (copyAll X Y T)) :
    CopySite pairedCode pairedMatch (wire.map X) (wire.map Y) (wire.map T)
      s.start s.right.start s.stop := by
  let a : (copyAll X Y T).Lbl := .inl (.inl ())
  let b : (copyAll X Y T).Lbl := .inr (.inl ())
  change CopySite _ _ _ _ _ (s.label a) (s.label b) _
  refine ⟨?_,?_,s.same a,s.same b⟩
  · rw [s.placed]
    exact ⟨_,rfl,rfl,rfl⟩
  · rw [s.placed]
    exact ⟨_,rfl,rfl,rfl⟩

theorem push_site (s : Place (put X true)) :
    pairedCode s.start = .put (wire.map X) true (.jump s.stop) := s.placed ()

theorem drain_site (s : Place (dropAll X)) :
    DrainSite pairedCode pairedMatch (wire.map X) s.start s.stop := by
  change DrainSite _ _ _ (s.label (.inl ())) _
  refine ⟨?_,s.same _⟩
  rewrite (config := { transparency := .default }) [s.placed]
  exact ⟨_,rfl,rfl,rfl⟩

theorem double_site (s : Place (Layout.dbl X Y T)) :
    DoubleAt pairedCode pairedMatch (wire.map X) (wire.map Y) (wire.map T) s.start s.stop :=
  ⟨_,_,_,_,s.left.copy_site,s.right.left.copy_site,s.right.right.drain_site⟩

theorem product_site (s : Place (Layout.mulU X S Y Z T)) :
    ProductSite pairedCode pairedMatch (wire.map X) (wire.map S) (wire.map Y)
      (wire.map Z) (wire.map T) s.start s.left.body.start s.left.body.right.start
      s.right.start s.stop := by
  let a : (Layout.mulU X S Y Z T).Lbl := .inl (.inl ())
  let b : (Layout.mulU X S Y Z T).Lbl := .inl (.inr (.inl (.inl ())))
  let c : (Layout.mulU X S Y Z T).Lbl := .inl (.inr (.inr (.inl ())))
  let d : (Layout.mulU X S Y Z T).Lbl := .inr (.inl ())
  change ProductSite _ _ _ _ _ _ _ (s.label a) (s.label b) (s.label c) (s.label d) _
  refine ⟨?_,s.left.body.copy_site,?_,s.same a,s.same d,s.distinct ?_,s.distinct ?_⟩
  · rw [s.placed]
    exact ⟨_,rfl,rfl,rfl⟩
  · rw [s.placed]
    exact ⟨_,rfl,rfl,rfl⟩
  · intro h
    cases Sum.inl.inj h
  · intro h
    cases Sum.inl.inj h

end Place
end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
