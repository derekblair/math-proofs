import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk018 : List (Fin 1291) := [180, 181, 182, 183, 184, 185, 186, 187, 188, 189]
theorem keyChunk018_pass : keyChunk018.all keyCheck=true := by decide
#print axioms keyChunk018_pass
end Stencil90
