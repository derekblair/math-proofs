import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk060 : List (Fin 1291) := [600, 601, 602, 603, 604, 605, 606, 607, 608, 609]
theorem keyChunk060_pass : keyChunk060.all keyCheck=true := by decide
#print axioms keyChunk060_pass
end Stencil90
