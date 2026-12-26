# Rebuilds the pre-diff frozen quag_d5.c from the final one by removing only the
# post-freeze print-types command (Y) and its printTypes hook, then prints sha256.
# Expected: 373f8cacc6c77198234384192df83e598a9a4d656b1b734a5c0add63787524db (FROZEN_BEFORE_DIFF.sha256)
import hashlib
L=open('quag_d5.c').read().split('\n')
a=[l for l in L if "cmd=='Y'" not in l and l!='static int printTypes=0;']
hook=' if(printTypes){ int k=0; while(k<len && cc[o[k]]>0) k++; for(int q=0;q<len;q++) printf("%s%d",q?",":"",o[q]); printf("|%d;",k);} '
a=[l.replace(hook,'') for l in a]
print(hashlib.sha256('\n'.join(a).encode()).hexdigest())
