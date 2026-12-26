import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk111 : List (Fin 1291) := [1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119]
theorem keyChunk111_pass : keyChunk111.all keyCheck=true := by decide
#print axioms keyChunk111_pass
end Stencil90
