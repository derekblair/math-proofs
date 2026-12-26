import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk117 : List (Fin 1291) := [1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179]
theorem keyChunk117_pass : keyChunk117.all keyCheck=true := by decide
#print axioms keyChunk117_pass
end Stencil90
