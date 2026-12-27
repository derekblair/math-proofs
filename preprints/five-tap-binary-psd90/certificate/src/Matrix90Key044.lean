import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk044 : List (Fin 1291) := [440, 441, 442, 443, 444, 445, 446, 447, 448, 449]
theorem keyChunk044_pass : keyChunk044.all keyCheck=true := by decide
#print axioms keyChunk044_pass
end Stencil90
