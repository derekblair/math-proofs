import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk017 : List (Fin 1291) := [170, 171, 172, 173, 174, 175, 176, 177, 178, 179]
theorem keyChunk017_pass : keyChunk017.all keyCheck=true := by decide
#print axioms keyChunk017_pass
end Stencil90
