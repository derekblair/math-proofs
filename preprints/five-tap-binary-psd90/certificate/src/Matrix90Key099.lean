import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk099 : List (Fin 1291) := [990, 991, 992, 993, 994, 995, 996, 997, 998, 999]
theorem keyChunk099_pass : keyChunk099.all keyCheck=true := by decide
#print axioms keyChunk099_pass
end Stencil90
