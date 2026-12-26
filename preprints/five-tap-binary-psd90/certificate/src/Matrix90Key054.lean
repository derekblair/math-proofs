import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk054 : List (Fin 1291) := [540, 541, 542, 543, 544, 545, 546, 547, 548, 549]
theorem keyChunk054_pass : keyChunk054.all keyCheck=true := by decide
#print axioms keyChunk054_pass
end Stencil90
