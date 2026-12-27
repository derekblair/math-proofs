import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk033 : List (Fin 1291) := [330, 331, 332, 333, 334, 335, 336, 337, 338, 339]
theorem keyChunk033_pass : keyChunk033.all keyCheck=true := by decide
#print axioms keyChunk033_pass
end Stencil90
