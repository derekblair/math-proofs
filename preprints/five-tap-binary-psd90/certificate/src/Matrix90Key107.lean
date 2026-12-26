import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk107 : List (Fin 1291) := [1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079]
theorem keyChunk107_pass : keyChunk107.all keyCheck=true := by decide
#print axioms keyChunk107_pass
end Stencil90
