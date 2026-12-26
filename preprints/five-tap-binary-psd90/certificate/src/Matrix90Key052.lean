import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk052 : List (Fin 1291) := [520, 521, 522, 523, 524, 525, 526, 527, 528, 529]
theorem keyChunk052_pass : keyChunk052.all keyCheck=true := by decide
#print axioms keyChunk052_pass
end Stencil90
