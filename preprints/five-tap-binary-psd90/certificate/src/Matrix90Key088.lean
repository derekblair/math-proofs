import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk088 : List (Fin 1291) := [880, 881, 882, 883, 884, 885, 886, 887, 888, 889]
theorem keyChunk088_pass : keyChunk088.all keyCheck=true := by decide
#print axioms keyChunk088_pass
end Stencil90
