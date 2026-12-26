import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk074 : List (Fin 1291) := [740, 741, 742, 743, 744, 745, 746, 747, 748, 749]
theorem keyChunk074_pass : keyChunk074.all keyCheck=true := by decide
#print axioms keyChunk074_pass
end Stencil90
