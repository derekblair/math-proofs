import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk123 : List (Fin 1291) := [1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239]
theorem keyChunk123_pass : keyChunk123.all keyCheck=true := by decide
#print axioms keyChunk123_pass
end Stencil90
