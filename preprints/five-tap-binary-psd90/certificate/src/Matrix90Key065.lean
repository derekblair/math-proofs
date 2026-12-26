import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk065 : List (Fin 1291) := [650, 651, 652, 653, 654, 655, 656, 657, 658, 659]
theorem keyChunk065_pass : keyChunk065.all keyCheck=true := by decide
#print axioms keyChunk065_pass
end Stencil90
