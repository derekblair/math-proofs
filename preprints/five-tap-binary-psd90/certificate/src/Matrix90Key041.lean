import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk041 : List (Fin 1291) := [410, 411, 412, 413, 414, 415, 416, 417, 418, 419]
theorem keyChunk041_pass : keyChunk041.all keyCheck=true := by decide
#print axioms keyChunk041_pass
end Stencil90
