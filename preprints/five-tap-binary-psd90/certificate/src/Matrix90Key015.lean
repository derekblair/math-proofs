import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk015 : List (Fin 1291) := [150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
theorem keyChunk015_pass : keyChunk015.all keyCheck=true := by decide
#print axioms keyChunk015_pass
end Stencil90
