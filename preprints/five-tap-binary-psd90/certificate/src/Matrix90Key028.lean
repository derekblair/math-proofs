import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk028 : List (Fin 1291) := [280, 281, 282, 283, 284, 285, 286, 287, 288, 289]
theorem keyChunk028_pass : keyChunk028.all keyCheck=true := by decide
#print axioms keyChunk028_pass
end Stencil90
