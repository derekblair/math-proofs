import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk078 : List (Fin 1291) := [780, 781, 782, 783, 784, 785, 786, 787, 788, 789]
theorem keyChunk078_pass : keyChunk078.all keyCheck=true := by decide
#print axioms keyChunk078_pass
end Stencil90
