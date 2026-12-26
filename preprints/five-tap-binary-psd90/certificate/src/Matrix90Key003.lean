import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk003 : List (Fin 1291) := [30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
theorem keyChunk003_pass : keyChunk003.all keyCheck=true := by decide
#print axioms keyChunk003_pass
end Stencil90
