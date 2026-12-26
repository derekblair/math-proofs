import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk118 : List (Fin 1291) := [1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189]
theorem keyChunk118_pass : keyChunk118.all keyCheck=true := by decide
#print axioms keyChunk118_pass
end Stencil90
