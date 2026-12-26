import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk038 : List (Fin 1291) := [380, 381, 382, 383, 384, 385, 386, 387, 388, 389]
theorem keyChunk038_pass : keyChunk038.all keyCheck=true := by decide
#print axioms keyChunk038_pass
end Stencil90
