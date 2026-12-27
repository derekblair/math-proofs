import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk035 : List (Fin 1291) := [350, 351, 352, 353, 354, 355, 356, 357, 358, 359]
theorem keyChunk035_pass : keyChunk035.all keyCheck=true := by decide
#print axioms keyChunk035_pass
end Stencil90
