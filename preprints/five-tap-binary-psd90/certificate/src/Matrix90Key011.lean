import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk011 : List (Fin 1291) := [110, 111, 112, 113, 114, 115, 116, 117, 118, 119]
theorem keyChunk011_pass : keyChunk011.all keyCheck=true := by decide
#print axioms keyChunk011_pass
end Stencil90
