import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk008 : List (Fin 1291) := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89]
theorem keyChunk008_pass : keyChunk008.all keyCheck=true := by decide
#print axioms keyChunk008_pass
end Stencil90
