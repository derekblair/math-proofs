import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk055 : List (Fin 1291) := [550, 551, 552, 553, 554, 555, 556, 557, 558, 559]
theorem keyChunk055_pass : keyChunk055.all keyCheck=true := by decide
#print axioms keyChunk055_pass
end Stencil90
