# Sensitivity of the weighted budget (CANDIDATE). 
import weighted_budget as W
from mpmath import mpf
for th in ('0.25','0.26'): print('theta',th,'eps0 = 10^%.3f'%float(W.threshold(theta=mpf(th))))
W.K_C0=mpf(37); print('DS-3 constant 37, theta 0.2: eps0 = 10^%.3f'%float(W.threshold()))
W.K_C0=mpf(44); W.EAP=mpf('1.5'); print('old factor |E_H(A\')|<=1.5Delta^3, theta 0.2: eps0 = 10^%.3f'%float(W.threshold()))
