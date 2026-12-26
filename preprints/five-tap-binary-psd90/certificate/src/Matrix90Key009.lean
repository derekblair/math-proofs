import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk009 : List (Fin 1291) := [90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
theorem keyChunk009_pass : keyChunk009.all keyCheck=true := by decide
#print axioms keyChunk009_pass
end Stencil90
