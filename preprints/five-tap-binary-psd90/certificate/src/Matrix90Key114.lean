import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk114 : List (Fin 1291) := [1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149]
theorem keyChunk114_pass : keyChunk114.all keyCheck=true := by decide
#print axioms keyChunk114_pass
end Stencil90
