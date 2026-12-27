import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk059 : List (Fin 1291) := [590, 591, 592, 593, 594, 595, 596, 597, 598, 599]
theorem keyChunk059_pass : keyChunk059.all keyCheck=true := by decide
#print axioms keyChunk059_pass
end Stencil90
