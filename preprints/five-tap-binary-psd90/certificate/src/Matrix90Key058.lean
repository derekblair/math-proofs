import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk058 : List (Fin 1291) := [580, 581, 582, 583, 584, 585, 586, 587, 588, 589]
theorem keyChunk058_pass : keyChunk058.all keyCheck=true := by decide
#print axioms keyChunk058_pass
end Stencil90
