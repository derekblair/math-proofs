module

public import K4D9P.QHV
import K4D9P.L43.Core.R0
import K4D9P.L43.Core.R1
import K4D9P.L43.Core.R2
import K4D9P.L43.Core.R3
import K4D9P.L43.Core.R4

/-! K4D9P.Q33.R — the five canonical QH cores of the (4,3) link as U-free `CoreQ 5` facts (cell (3,3); native, Neon
review pending). -/

@[expose] public section
namespace K4D9P.Q33.R
open K4D9C K4D9P

universe u

theorem q0 : CoreQ.{u} 5 44336 := CoreQ.ofCert K4D9P.L43.Core.R0.cert (by decide)
theorem q1 : CoreQ.{u} 5 48177 := CoreQ.ofCert K4D9P.L43.Core.R1.cert (by decide)
theorem q2 : CoreQ.{u} 5 48752 := CoreQ.ofCert K4D9P.L43.Core.R2.cert (by decide)
theorem q3 : CoreQ.{u} 5 49058 := CoreQ.ofCert K4D9P.L43.Core.R3.cert (by decide)
theorem q4 : CoreQ.{u} 5 63378 := CoreQ.ofCert K4D9P.L43.Core.R4.cert (by decide)

end K4D9P.Q33.R
end
