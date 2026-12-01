#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
cc -shared -fPIC -O3 -o cycle_large.so cycle_large.c
python3 native_reference.py
python3 wide_control.py
python3 x0_highq_proj_prefix.py M B J N M X
python3 x0_m_lowanchor.py P
python3 x0_m_lowanchor.py Q
python3 x0_highq_o1.py J B J N X P Q
python3 x0_marked_h_residual_correct.py M
python3 x0_marked_h_residual_correct.py J
