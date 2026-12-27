import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk077 : List (Fin 1291) := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779]
theorem keyChunk077_pass : keyChunk077.all keyCheck=true := by decide
#print axioms keyChunk077_pass
end Stencil90
