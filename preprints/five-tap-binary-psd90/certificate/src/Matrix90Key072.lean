import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk072 : List (Fin 1291) := [720, 721, 722, 723, 724, 725, 726, 727, 728, 729]
theorem keyChunk072_pass : keyChunk072.all keyCheck=true := by decide
#print axioms keyChunk072_pass
end Stencil90
