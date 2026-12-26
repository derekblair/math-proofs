import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk073 : List (Fin 1291) := [730, 731, 732, 733, 734, 735, 736, 737, 738, 739]
theorem keyChunk073_pass : keyChunk073.all keyCheck=true := by decide
#print axioms keyChunk073_pass
end Stencil90
