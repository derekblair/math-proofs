import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk000 : List (Fin 1291) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
theorem keyChunk000_pass : keyChunk000.all keyCheck=true := by decide
#print axioms keyChunk000_pass
end Stencil90
