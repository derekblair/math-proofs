import pickle,sys,inspect
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
v={}; src=open('../r22/verify_r10_beta2.py').read().split("if __name__")[0]
src=src.replace("    pareto_tbl = {}\n","    return locals()\n    pareto_tbl = {}\n",1)
exec(compile(src,'v','exec'),v)
F=v['F']
tgt=[((4,4,4,0),13),((3,4,4,0),2),((5,5,5,0),2)]
for p in v['enumerate_profiles'](4):
    if p['n222']==7 and p['n333']==222 and p['cp2']==0 and p['cp3']==0 and p['e']==0 and sorted((t[:4],c) for t,c in p['nonfree'])==sorted(tgt) and p['edges'][5]==0:
        ev=v['eval_profile'](p,3,2)
        Lc=v['stage2_test'](p,ev,3,2,F(10**6),15)
        if not isinstance(Lc,dict): print(Lc); continue
        print("edges",p['edges'],"nonfree",p['nonfree'])
        for k in ['z_min','z_max','zpair_min','zpair_max','U_diff','D','S_plus','S_minus','cap_minus','z_sum_tot','V_tot','Delta4_plus','Phi_pos','Phi_neg','Psi_pos','Psi_neg']: print(" ",k,Lc[k])
        z=[4,4,1,1,1,1]
        print("  zcontr",Lc['check_z_contrasts'](z,0),"balance",v['check_balance_strong'](z,0,Lc['D'],Lc['S_plus'],Lc['S_minus'],Lc['cap_minus'],Lc['z_sum_tot']))
