import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk049 : List (Fin 1291) := [490, 491, 492, 493, 494, 495, 496, 497, 498, 499]
theorem keyChunk049_pass : keyChunk049.all keyCheck=true := by decide
#print axioms keyChunk049_pass
end Stencil90
