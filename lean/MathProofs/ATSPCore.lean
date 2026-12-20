import MathProofs.ATSPCore.Bits
import MathProofs.ATSPCore.RecoveryCost
import MathProofs.ATSPCore.PricePair
import MathProofs.ATSPCore.GuardTests
import MathProofs.ATSPCore.StructuredTime
import MathProofs.ATSPCore.TickRates
import MathProofs.ATSPCore.SelectBits
import MathProofs.ATSPCore.FullRecovery
import MathProofs.ATSPCore.TapeBounds
import MathProofs.ATSPCore.TapeRecovery
import MathProofs.ATSPCore.TapeLength
import MathProofs.ATSPCore.CellSearch
import MathProofs.ATSPCore.CellFront
import MathProofs.ATSPCore.CellWordEval
import MathProofs.ATSPCore.CellDispatch
import MathProofs.ATSPCore.TypedDispatch
import MathProofs.ATSPCore.Restricted
import MathProofs.ATSPCore.RestrictedRates
import MathProofs.ATSPCore.TypedGates
import MathProofs.ATSPCore.TypedRecognition
import MathProofs.ATSPCore.TypedGuessGates
import MathProofs.ATSPCore.TypedGuessRecognition
import MathProofs.ATSPCore.TypedGuessSearch
import MathProofs.ATSPCore.TypedSmall
import MathProofs.ATSPCore.TypedSmallGates
import MathProofs.ATSPCore.TypedSmallSearch
import MathProofs.ATSPCore.CellBlocks
import MathProofs.ATSPCore.CellEmit
import MathProofs.ATSPCore.CellEmitPrograms
import MathProofs.ATSPCore.CellTree
import MathProofs.ATSPCore.CellTreePrograms
import MathProofs.ATSPCore.CellWrite
import MathProofs.ATSPCore.CellWritePrograms
import MathProofs.ATSPCore.CellWriteTree
import MathProofs.ATSPCore.CellWriteDesc

/-! Exact structured-core tour solver and component bounds.
See the preprint and verification record for resource assumptions. -/
