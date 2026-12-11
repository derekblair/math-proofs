import numpy as np, bb28
from scipy.optimize import linprog
orig=bb28.leaf_cert
def lc(A,lo,hi,lb,ub):
    r=orig(A,lo,hi,lb,ub)
    if r is None:
        np.savez('/var/tmp/e934/r28_leaf.npz',A=A,lo=lo,hi=hi,lb=lb,ub=ub)
        res=linprog(np.zeros(A.shape[1]),A_ub=np.vstack([A[np.isfinite(hi)],-A[np.isfinite(lo)]]),b_ub=np.concatenate([hi[np.isfinite(hi)],-lo[np.isfinite(lo)]]),bounds=list(zip(lb,ub)),method='highs')
        print("primal status",res.status,res.message)
    return r
bb28.leaf_cert=lc
import sys; sys.argv=['x','100']
exec(open('p3cert.py').read())
