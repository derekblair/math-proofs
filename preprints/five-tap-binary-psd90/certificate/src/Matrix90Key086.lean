import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk086 : List (Fin 1291) := [860, 861, 862, 863, 864, 865, 866, 867, 868, 869]
theorem keyChunk086_pass : keyChunk086.all keyCheck=true := by decide
#print axioms keyChunk086_pass
end Stencil90
