import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk013 : List (Fin 1291) := [130, 131, 132, 133, 134, 135, 136, 137, 138, 139]
theorem keyChunk013_pass : keyChunk013.all keyCheck=true := by decide
#print axioms keyChunk013_pass
end Stencil90
