import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk016 : List (Fin 1291) := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169]
theorem keyChunk016_pass : keyChunk016.all keyCheck=true := by decide
#print axioms keyChunk016_pass
end Stencil90
