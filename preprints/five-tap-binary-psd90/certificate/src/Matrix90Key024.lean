import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk024 : List (Fin 1291) := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249]
theorem keyChunk024_pass : keyChunk024.all keyCheck=true := by decide
#print axioms keyChunk024_pass
end Stencil90
