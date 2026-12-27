import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk109 : List (Fin 1291) := [1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099]
theorem keyChunk109_pass : keyChunk109.all keyCheck=true := by decide
#print axioms keyChunk109_pass
end Stencil90
