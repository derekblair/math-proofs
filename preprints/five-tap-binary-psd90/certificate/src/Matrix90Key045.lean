import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk045 : List (Fin 1291) := [450, 451, 452, 453, 454, 455, 456, 457, 458, 459]
theorem keyChunk045_pass : keyChunk045.all keyCheck=true := by decide
#print axioms keyChunk045_pass
end Stencil90
