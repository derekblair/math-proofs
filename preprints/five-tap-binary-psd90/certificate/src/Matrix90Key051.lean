import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk051 : List (Fin 1291) := [510, 511, 512, 513, 514, 515, 516, 517, 518, 519]
theorem keyChunk051_pass : keyChunk051.all keyCheck=true := by decide
#print axioms keyChunk051_pass
end Stencil90
