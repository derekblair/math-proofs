import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk039 : List (Fin 1291) := [390, 391, 392, 393, 394, 395, 396, 397, 398, 399]
theorem keyChunk039_pass : keyChunk039.all keyCheck=true := by decide
#print axioms keyChunk039_pass
end Stencil90
