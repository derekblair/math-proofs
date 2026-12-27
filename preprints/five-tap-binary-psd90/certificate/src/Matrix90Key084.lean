import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk084 : List (Fin 1291) := [840, 841, 842, 843, 844, 845, 846, 847, 848, 849]
theorem keyChunk084_pass : keyChunk084.all keyCheck=true := by decide
#print axioms keyChunk084_pass
end Stencil90
