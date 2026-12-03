# native driver: rerun Neon's gate0b Mode A (regenerable; /tmp copy was wiped) and save the certificate data
import sys, pickle, json
sys.path.insert(0, '/workspace/research/STRC6/k4d9/neon_scripts/gate0b')
import gate0b
res, data = gate0b.run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                                       use_dense7_in_9v=True, hereditary_sc_prune=True, verbose=True)
keep = {k: data[k] for k in ('sccyc_certs', 'sc9_certs', 'part41_certs', 'sc10_certs', 'close10_e25', 'close11',
                             'post_sc_qh_survs', 'certs_9_10', 'certs_10_11', 'viable9_indices', 'viable10_indices')}
for b in ('bank9', 'bank10', 'bank11'):
    keep[b + '_reps'] = data[b].reps_nat
pickle.dump({'res': res, 'data': keep}, open('b0data.pkl', 'wb'))
json.dump(res, open('b0res.json', 'w'), indent=1, default=str)
print('saved')
