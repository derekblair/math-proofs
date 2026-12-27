import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk081 : List (Fin 1291) := [810, 811, 812, 813, 814, 815, 816, 817, 818, 819]
theorem keyChunk081_pass : keyChunk081.all keyCheck=true := by decide
#print axioms keyChunk081_pass
end Stencil90
