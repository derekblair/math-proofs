import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk097 : List (Fin 1291) := [970, 971, 972, 973, 974, 975, 976, 977, 978, 979]
theorem keyChunk097_pass : keyChunk097.all keyCheck=true := by decide
#print axioms keyChunk097_pass
end Stencil90
