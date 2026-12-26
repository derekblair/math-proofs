import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk100 : List (Fin 1291) := [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009]
theorem keyChunk100_pass : keyChunk100.all keyCheck=true := by decide
#print axioms keyChunk100_pass
end Stencil90
