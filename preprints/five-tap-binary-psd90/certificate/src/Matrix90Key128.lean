import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk128 : List (Fin 1291) := [1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289]
theorem keyChunk128_pass : keyChunk128.all keyCheck=true := by decide
#print axioms keyChunk128_pass
end Stencil90
