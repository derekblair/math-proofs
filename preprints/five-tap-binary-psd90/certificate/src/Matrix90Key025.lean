import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk025 : List (Fin 1291) := [250, 251, 252, 253, 254, 255, 256, 257, 258, 259]
theorem keyChunk025_pass : keyChunk025.all keyCheck=true := by decide
#print axioms keyChunk025_pass
end Stencil90
