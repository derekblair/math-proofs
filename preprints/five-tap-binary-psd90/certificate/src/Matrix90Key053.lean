import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk053 : List (Fin 1291) := [530, 531, 532, 533, 534, 535, 536, 537, 538, 539]
theorem keyChunk053_pass : keyChunk053.all keyCheck=true := by decide
#print axioms keyChunk053_pass
end Stencil90
