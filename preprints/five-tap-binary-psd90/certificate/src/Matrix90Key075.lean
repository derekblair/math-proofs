import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk075 : List (Fin 1291) := [750, 751, 752, 753, 754, 755, 756, 757, 758, 759]
theorem keyChunk075_pass : keyChunk075.all keyCheck=true := by decide
#print axioms keyChunk075_pass
end Stencil90
