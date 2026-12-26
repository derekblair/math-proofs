import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk067 : List (Fin 1291) := [670, 671, 672, 673, 674, 675, 676, 677, 678, 679]
theorem keyChunk067_pass : keyChunk067.all keyCheck=true := by decide
#print axioms keyChunk067_pass
end Stencil90
