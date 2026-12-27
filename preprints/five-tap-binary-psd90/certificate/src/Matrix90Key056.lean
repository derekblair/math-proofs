import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk056 : List (Fin 1291) := [560, 561, 562, 563, 564, 565, 566, 567, 568, 569]
theorem keyChunk056_pass : keyChunk056.all keyCheck=true := by decide
#print axioms keyChunk056_pass
end Stencil90
