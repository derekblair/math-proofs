import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk042 : List (Fin 1291) := [420, 421, 422, 423, 424, 425, 426, 427, 428, 429]
theorem keyChunk042_pass : keyChunk042.all keyCheck=true := by decide
#print axioms keyChunk042_pass
end Stencil90
