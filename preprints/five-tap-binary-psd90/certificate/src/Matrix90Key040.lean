import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk040 : List (Fin 1291) := [400, 401, 402, 403, 404, 405, 406, 407, 408, 409]
theorem keyChunk040_pass : keyChunk040.all keyCheck=true := by decide
#print axioms keyChunk040_pass
end Stencil90
