import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk014 : List (Fin 1291) := [140, 141, 142, 143, 144, 145, 146, 147, 148, 149]
theorem keyChunk014_pass : keyChunk014.all keyCheck=true := by decide
#print axioms keyChunk014_pass
end Stencil90
