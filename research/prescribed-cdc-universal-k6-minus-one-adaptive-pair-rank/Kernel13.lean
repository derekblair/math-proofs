import Std

/-- Arithmetic of the protected-path six-mark kernel with at most `cherries` terminal forks. -/
theorem six_mark_kernel_accounting
    (cherries skeleton shafts kept gaps sites internal physical : Nat)
    (hs : skeleton + 2 ≤ 2*cherries) (ht : shafts + 3 ≤ 2*cherries)
    (hp : kept ≤ 200) (hg : gaps ≤ shafts+kept) (hw : sites ≤ 63*gaps)
    (hi : internal ≤ skeleton+kept+sites)
    (hn : physical = 2*internal+2) : physical ≤ 25220 + 256*cherries := by
  omega

theorem thirteen_cherry_kernel_accounting
    (skeleton shafts kept gaps sites internal physical : Nat)
    (hs : skeleton ≤ 24) (ht : shafts ≤ 23) (hp : kept ≤ 200)
    (hg : gaps ≤ shafts+kept) (hw : sites ≤ 63*gaps)
    (hi : internal ≤ skeleton+kept+sites)
    (hn : physical = 2*internal+2) : physical ≤ 28548 := by
  omega

#print axioms six_mark_kernel_accounting
#print axioms thirteen_cherry_kernel_accounting
