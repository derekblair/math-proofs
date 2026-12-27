import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk062 : List (Fin 1291) := [620, 621, 622, 623, 624, 625, 626, 627, 628, 629]
theorem keyChunk062_pass : keyChunk062.all keyCheck=true := by decide
#print axioms keyChunk062_pass
end Stencil90
