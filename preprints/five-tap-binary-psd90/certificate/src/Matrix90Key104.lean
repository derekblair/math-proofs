import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk104 : List (Fin 1291) := [1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049]
theorem keyChunk104_pass : keyChunk104.all keyCheck=true := by decide
#print axioms keyChunk104_pass
end Stencil90
