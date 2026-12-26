import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk047 : List (Fin 1291) := [470, 471, 472, 473, 474, 475, 476, 477, 478, 479]
theorem keyChunk047_pass : keyChunk047.all keyCheck=true := by decide
#print axioms keyChunk047_pass
end Stencil90
