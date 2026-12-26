import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk066 : List (Fin 1291) := [660, 661, 662, 663, 664, 665, 666, 667, 668, 669]
theorem keyChunk066_pass : keyChunk066.all keyCheck=true := by decide
#print axioms keyChunk066_pass
end Stencil90
