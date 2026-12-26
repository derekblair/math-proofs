import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk046 : List (Fin 1291) := [460, 461, 462, 463, 464, 465, 466, 467, 468, 469]
theorem keyChunk046_pass : keyChunk046.all keyCheck=true := by decide
#print axioms keyChunk046_pass
end Stencil90
