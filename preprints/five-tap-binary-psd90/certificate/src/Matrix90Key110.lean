import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk110 : List (Fin 1291) := [1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109]
theorem keyChunk110_pass : keyChunk110.all keyCheck=true := by decide
#print axioms keyChunk110_pass
end Stencil90
