import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk115 : List (Fin 1291) := [1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159]
theorem keyChunk115_pass : keyChunk115.all keyCheck=true := by decide
#print axioms keyChunk115_pass
end Stencil90
