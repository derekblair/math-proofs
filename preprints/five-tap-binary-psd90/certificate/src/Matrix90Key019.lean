import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk019 : List (Fin 1291) := [190, 191, 192, 193, 194, 195, 196, 197, 198, 199]
theorem keyChunk019_pass : keyChunk019.all keyCheck=true := by decide
#print axioms keyChunk019_pass
end Stencil90
