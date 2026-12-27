import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk037 : List (Fin 1291) := [370, 371, 372, 373, 374, 375, 376, 377, 378, 379]
theorem keyChunk037_pass : keyChunk037.all keyCheck=true := by decide
#print axioms keyChunk037_pass
end Stencil90
