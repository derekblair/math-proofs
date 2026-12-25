import HubRangeJoin
import R737
import R738
import R739
import R740
import R741
import R742
import R743
import R744
import R745
import R746
import R747
import R748
import R749
import R750
import R751
import R752
import R753
import R754
import R755
import R756
namespace HubEndpointCheck
theorem rowsGroup12 : rows 737 756=true := (rows_join (l:=737) (m:=746) (h:=756) (by decide) (by decide) (rows_join (l:=737) (m:=741) (h:=746) (by decide) (by decide) (rows_join (l:=737) (m:=738) (h:=741) (by decide) (by decide) (rows_join (l:=737) (m:=737) (h:=738) (by decide) (by decide) checkedR737 checkedR738) (rows_join (l:=739) (m:=739) (h:=741) (by decide) (by decide) checkedR739 (rows_join (l:=740) (m:=740) (h:=741) (by decide) (by decide) checkedR740 checkedR741))) (rows_join (l:=742) (m:=743) (h:=746) (by decide) (by decide) (rows_join (l:=742) (m:=742) (h:=743) (by decide) (by decide) checkedR742 checkedR743) (rows_join (l:=744) (m:=744) (h:=746) (by decide) (by decide) checkedR744 (rows_join (l:=745) (m:=745) (h:=746) (by decide) (by decide) checkedR745 checkedR746)))) (rows_join (l:=747) (m:=751) (h:=756) (by decide) (by decide) (rows_join (l:=747) (m:=748) (h:=751) (by decide) (by decide) (rows_join (l:=747) (m:=747) (h:=748) (by decide) (by decide) checkedR747 checkedR748) (rows_join (l:=749) (m:=749) (h:=751) (by decide) (by decide) checkedR749 (rows_join (l:=750) (m:=750) (h:=751) (by decide) (by decide) checkedR750 checkedR751))) (rows_join (l:=752) (m:=753) (h:=756) (by decide) (by decide) (rows_join (l:=752) (m:=752) (h:=753) (by decide) (by decide) checkedR752 checkedR753) (rows_join (l:=754) (m:=754) (h:=756) (by decide) (by decide) checkedR754 (rows_join (l:=755) (m:=755) (h:=756) (by decide) (by decide) checkedR755 checkedR756)))))
#print axioms rowsGroup12
end HubEndpointCheck
