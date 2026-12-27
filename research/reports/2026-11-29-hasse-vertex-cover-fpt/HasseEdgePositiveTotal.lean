import HasseEdgeProof00
import HasseEdgeProof01
import HasseEdgeProof02
import HasseEdgeProof03
import HasseEdgeProof04
import HasseEdgeProof05
import HasseEdgeProof06
import HasseEdgeProof07
import HasseEdgeProof08
import HasseEdgeProof09
import HasseEdgeProof10
import HasseEdgeProof11
import HasseEdgeProof12
import HasseEdgeProof13
import HasseEdgeProof14
import HasseEdgeProof15
import HasseEdgeProof16
import HasseEdgeProof17
import HasseEdgeProof18
import HasseEdgeProof19
import HasseEdgeProof20
import HasseEdgeProof21
import HasseEdgeProof22
import HasseEdgeProof23
import HasseEdgeProof24
import HasseEdgeProof25
import HasseEdgeProof26
import HasseEdgeProof27
import HasseEdgeProof28
import HasseEdgeProof29
import HasseEdgeProof30
import HasseEdgeProof31
import HasseEdgeProof32
import HasseEdgeProof33
import HasseEdgeProof34
import HasseEdgeProof35
import HasseEdgeProof36
import HasseEdgeProof37
import HasseEdgeProof38
import HasseEdgeProof39
import HasseEdgeProof40
import HasseEdgeProof41
import HasseEdgeProof42
import HasseEdgeProof43
import HasseEdgeProof44
import HasseEdgeProof45
import HasseEdgeProof46
import HasseEdgeProof47
import HasseEdgeProof48
import HasseEdgeProof49
import HasseEdgeProof50
import HasseEdgeProof51
import HasseEdgeProof52
import HasseEdgeProof53
import HasseEdgeProof54
import HasseEdgeProof55
import HasseEdgeProof56
import HasseEdgeProof57
import HasseEdgeProof58
import HasseEdgeProof59
import HasseEdgeProof60
import HasseEdgeProof61
import HasseEdgeProof62
import HasseEdgeProof63

/-! Join the 256 ordered batches. The amount in the conclusion
is checked against their sum by definitional equality. -/
namespace HasseCounting.Stack.Minor.Tails
set_option maxHeartbeats 2000000

theorem positive_bits : totalJobs Job.count = 37278589560845 := by
  have h0 := (Span.join (Span.join (Span.join span00 span01) (Span.join span02 span03)) (Span.join (Span.join span04 span05) (Span.join span06 span07)))
  have h1 := (Span.join (Span.join (Span.join span08 span09) (Span.join span10 span11)) (Span.join (Span.join span12 span13) (Span.join span14 span15)))
  have h2 := (Span.join (Span.join (Span.join span16 span17) (Span.join span18 span19)) (Span.join (Span.join span20 span21) (Span.join span22 span23)))
  have h3 := (Span.join (Span.join (Span.join span24 span25) (Span.join span26 span27)) (Span.join (Span.join span28 span29) (Span.join span30 span31)))
  have h4 := (Span.join (Span.join (Span.join span32 span33) (Span.join span34 span35)) (Span.join (Span.join span36 span37) (Span.join span38 span39)))
  have h5 := (Span.join (Span.join (Span.join span40 span41) (Span.join span42 span43)) (Span.join (Span.join span44 span45) (Span.join span46 span47)))
  have h6 := (Span.join (Span.join (Span.join span48 span49) (Span.join span50 span51)) (Span.join (Span.join span52 span53) (Span.join span54 span55)))
  have h7 := (Span.join (Span.join (Span.join span56 span57) (Span.join span58 span59)) (Span.join (Span.join span60 span61) (Span.join span62 span63)))
  have allRows := (Span.join (Span.join (Span.join h0 h1) (Span.join h2 h3)) (Span.join (Span.join h4 h5) (Span.join h6 h7)))
  exact Span.complete allRows

end HasseCounting.Stack.Minor.Tails
