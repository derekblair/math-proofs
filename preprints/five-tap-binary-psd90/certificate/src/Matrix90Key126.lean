import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk126 : List (Fin 1291) := [1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269]
theorem keyChunk126_pass : keyChunk126.all keyCheck=true := by decide
#print axioms keyChunk126_pass
end Stencil90
