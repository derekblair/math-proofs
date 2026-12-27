import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk106 : List (Fin 1291) := [1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069]
theorem keyChunk106_pass : keyChunk106.all keyCheck=true := by decide
#print axioms keyChunk106_pass
end Stencil90
