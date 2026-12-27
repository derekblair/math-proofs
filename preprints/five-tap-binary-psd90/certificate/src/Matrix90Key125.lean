import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk125 : List (Fin 1291) := [1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259]
theorem keyChunk125_pass : keyChunk125.all keyCheck=true := by decide
#print axioms keyChunk125_pass
end Stencil90
