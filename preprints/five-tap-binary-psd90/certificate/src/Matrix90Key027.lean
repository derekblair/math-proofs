import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk027 : List (Fin 1291) := [270, 271, 272, 273, 274, 275, 276, 277, 278, 279]
theorem keyChunk027_pass : keyChunk027.all keyCheck=true := by decide
#print axioms keyChunk027_pass
end Stencil90
