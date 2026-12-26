import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk080 : List (Fin 1291) := [800, 801, 802, 803, 804, 805, 806, 807, 808, 809]
theorem keyChunk080_pass : keyChunk080.all keyCheck=true := by decide
#print axioms keyChunk080_pass
end Stencil90
