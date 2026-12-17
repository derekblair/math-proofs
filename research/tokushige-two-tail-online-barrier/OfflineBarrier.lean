import OnlineBarrier
namespace TokushigeTwoTail

def shiftedStart : TwoRows := ((2,-2,1),(5,-2,-2))
def firstFixed : Block := (2,((0,6,0),(0,0,6)))
def secondFixed : Block := (2,((0,0,6),(0,0,6)))

/-- With an arbitrary in-band initial marking, even offline choice of the
two common rotations need not preserve both final bands. -/
theorem two_block_fixed_barrier :
    good shiftedStart = true ∧ valid firstFixed ∧ valid secondFixed ∧
    ∀ j j' : Fin 3, good (next (next shiftedStart firstFixed j) secondFixed j') = false :=
  by decide

def avgTarget : TwoRows := ((-1,2,-1),(-4,2,2))
def plusTwo (s t : TwoRows) : TwoRows :=
  (plus s.1 t.1 0, plus s.2 t.2 0)
def origin : TwoRows := ((0,0,0),(0,0,0))

/-- Fractional half-half choices can hit an integral target, but the
two fixed blocks refute universal rounding at that target. -/
theorem integral_midpoint :
    plusTwo shiftedStart avgTarget = initial ∧
    plusTwo
      (plusTwo (next origin firstFixed 0) (next origin firstFixed 1))
      (plusTwo (next origin secondFixed 0) (next origin secondFixed 1))
      = plusTwo avgTarget avgTarget := by decide

#print axioms two_block_fixed_barrier
#print axioms integral_midpoint
end TokushigeTwoTail
