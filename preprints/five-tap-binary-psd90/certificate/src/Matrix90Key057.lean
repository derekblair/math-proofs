import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk057 : List (Fin 1291) := [570, 571, 572, 573, 574, 575, 576, 577, 578, 579]
theorem keyChunk057_pass : keyChunk057.all keyCheck=true := by decide
#print axioms keyChunk057_pass
end Stencil90
