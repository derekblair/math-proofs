import HubRangeJoin
import R997
import R998
import R999
namespace HubEndpointCheck
theorem rowsGroup25 : rows 997 999=true := (rows_join (l:=997) (m:=997) (h:=999) (by decide) (by decide) checkedR997 (rows_join (l:=998) (m:=998) (h:=999) (by decide) (by decide) checkedR998 checkedR999))
#print axioms rowsGroup25
end HubEndpointCheck
