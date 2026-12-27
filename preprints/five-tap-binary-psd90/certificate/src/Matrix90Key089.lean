import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk089 : List (Fin 1291) := [890, 891, 892, 893, 894, 895, 896, 897, 898, 899]
theorem keyChunk089_pass : keyChunk089.all keyCheck=true := by decide
#print axioms keyChunk089_pass
end Stencil90
