import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk034 : List (Fin 1291) := [340, 341, 342, 343, 344, 345, 346, 347, 348, 349]
theorem keyChunk034_pass : keyChunk034.all keyCheck=true := by decide
#print axioms keyChunk034_pass
end Stencil90
