import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk010 : List (Fin 1291) := [100, 101, 102, 103, 104, 105, 106, 107, 108, 109]
theorem keyChunk010_pass : keyChunk010.all keyCheck=true := by decide
#print axioms keyChunk010_pass
end Stencil90
