import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk095 : List (Fin 1291) := [950, 951, 952, 953, 954, 955, 956, 957, 958, 959]
theorem keyChunk095_pass : keyChunk095.all keyCheck=true := by decide
#print axioms keyChunk095_pass
end Stencil90
