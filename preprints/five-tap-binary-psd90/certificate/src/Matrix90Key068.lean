import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk068 : List (Fin 1291) := [680, 681, 682, 683, 684, 685, 686, 687, 688, 689]
theorem keyChunk068_pass : keyChunk068.all keyCheck=true := by decide
#print axioms keyChunk068_pass
end Stencil90
