import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk082 : List (Fin 1291) := [820, 821, 822, 823, 824, 825, 826, 827, 828, 829]
theorem keyChunk082_pass : keyChunk082.all keyCheck=true := by decide
#print axioms keyChunk082_pass
end Stencil90
