import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk076 : List (Fin 1291) := [760, 761, 762, 763, 764, 765, 766, 767, 768, 769]
theorem keyChunk076_pass : keyChunk076.all keyCheck=true := by decide
#print axioms keyChunk076_pass
end Stencil90
