import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk070 : List (Fin 1291) := [700, 701, 702, 703, 704, 705, 706, 707, 708, 709]
theorem keyChunk070_pass : keyChunk070.all keyCheck=true := by decide
#print axioms keyChunk070_pass
end Stencil90
