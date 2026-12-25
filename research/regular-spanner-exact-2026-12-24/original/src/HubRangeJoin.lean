import HubEndpointTransportModular
namespace HubEndpointCheck
theorem rows_join {l m h : ℕ} (hl : l≤m) (hm : m<h) (h0 : rows l m=true) (h1 : rows (m+1) h=true) : rows l h=true := by
  rw [rows_append hl hm,h0,h1]
  rfl
#print axioms rows_join
end HubEndpointCheck
