import HasseAntichainClock

/-! Concrete thresholds for both unmodified programs at their original
widths. Only scalar arithmetic is reduced by the kernel. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Points
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem instance_of_prices (n p a : ℕ)
    (prices : antichainPaired n = p ∧ antichainAdaptive n = a) :
    AntichainBudgets (antichain n) p a := by
  rw [← prices.1, ← prices.2]
  exact antichain_budgets (antichain n) ((emptyCore_iff _).mpr (antichain_cover n))

theorem antichain_zero :
    AntichainBudgets (antichain 0) 54806021878359603266699481585837885 168 :=
  instance_of_prices _ _ _ (by decide)

theorem antichain_one :
    AntichainBudgets (antichain 1) 3926494886515128319412354868614393986 388 :=
  instance_of_prices _ _ _ (by decide)

theorem antichain_two :
    AntichainBudgets (antichain 2) 49655135062785458132591290720731270409 994 :=
  instance_of_prices _ _ _ (by decide)

theorem antichain_three :
    AntichainBudgets (antichain 3) 307583769284207730852508862778102062520 2577 :=
  instance_of_prices _ _ _ (by decide)

theorem antichain_four :
    AntichainBudgets (antichain 4) 1285788187821335833685569005854817872153 6268 :=
  instance_of_prices _ _ _ (by decide)

theorem antichain_five :
    AntichainBudgets (antichain 5) 4185243396679993687190825725708431330298 13978 :=
  instance_of_prices _ _ _ (by decide)

end HasseCounting.Stack.SampleSweep.Segment
