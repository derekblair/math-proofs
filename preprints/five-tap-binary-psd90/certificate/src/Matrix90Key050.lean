import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk050 : List (Fin 1291) := [500, 501, 502, 503, 504, 505, 506, 507, 508, 509]
theorem keyChunk050_pass : keyChunk050.all keyCheck=true := by decide
#print axioms keyChunk050_pass
end Stencil90
