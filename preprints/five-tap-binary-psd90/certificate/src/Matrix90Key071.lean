import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk071 : List (Fin 1291) := [710, 711, 712, 713, 714, 715, 716, 717, 718, 719]
theorem keyChunk071_pass : keyChunk071.all keyCheck=true := by decide
#print axioms keyChunk071_pass
end Stencil90
