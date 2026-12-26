import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk022 : List (Fin 1291) := [220, 221, 222, 223, 224, 225, 226, 227, 228, 229]
theorem keyChunk022_pass : keyChunk022.all keyCheck=true := by decide
#print axioms keyChunk022_pass
end Stencil90
