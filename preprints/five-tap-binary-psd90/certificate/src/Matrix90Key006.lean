import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk006 : List (Fin 1291) := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69]
theorem keyChunk006_pass : keyChunk006.all keyCheck=true := by decide
#print axioms keyChunk006_pass
end Stencil90
