import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk064 : List (Fin 1291) := [640, 641, 642, 643, 644, 645, 646, 647, 648, 649]
theorem keyChunk064_pass : keyChunk064.all keyCheck=true := by decide
#print axioms keyChunk064_pass
end Stencil90
