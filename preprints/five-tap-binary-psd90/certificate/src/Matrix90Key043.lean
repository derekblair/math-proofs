import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk043 : List (Fin 1291) := [430, 431, 432, 433, 434, 435, 436, 437, 438, 439]
theorem keyChunk043_pass : keyChunk043.all keyCheck=true := by decide
#print axioms keyChunk043_pass
end Stencil90
