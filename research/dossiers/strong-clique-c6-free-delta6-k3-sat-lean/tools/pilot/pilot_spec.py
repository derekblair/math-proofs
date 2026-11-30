#!/usr/bin/env python3
"""Shared job definitions for Gate 0B pilot J01..J18 (PLAN_D6_v2 §6 + Errata E1)."""

from dataclasses import dataclass
from typing import List, Optional
import sys

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_serializer import LeafSpecD6


@dataclass(frozen=True)
class PilotJob:
    order: int
    job_id: str
    spec: LeafSpecD6
    T: int
    is_sat_ctrl: bool
    need_sat: Optional[int]
    need_drat: Optional[int]
    need_lrat: Optional[int]
    need_cake: Optional[int]


PILOT_JOBS: List[PilotJob] = [
    # Part A: 5 SAT non-vacuity controls
    PilotJob(1,  "J01_CTRL_S11_k3", LeafSpecD6(12, 7, "light", 3, 1, 1, False), 15, True, 250, None, None, None),
    PilotJob(2,  "J02_CTRL_S11_k1", LeafSpecD6(12, 8, "light", 1, 4, 1, False), 15, True, 250, None, None, None),
    PilotJob(3,  "J03_CTRL_S11_k2", LeafSpecD6(12, 8, "light", 2, 2, 2, False), 15, True, 250, None, None, None),
    PilotJob(4,  "J04_P1_CTRL_k0",  LeafSpecD6(15, 7, "light", 0, 5, 0, True),  20, True, 250, None, None, None),
    PilotJob(5,  "J05_CTRL_unspl",  LeafSpecD6(15, 7, "unsplit", 0, 0, 0, False), 20, True, 300, None, None, None),
    # Part B: 13 UNSAT LRAT + cake_lpr_safe pilot leaves (Errata E1: J06 cake need 300 -> 400)
    PilotJob(6,  "J06_P0_r12",      LeafSpecD6(13, 12, "r12Light", 0, 5, 5, False), 21, False, None, None, 250, 400),
    PilotJob(7,  "J07_P10",         LeafSpecD6(14, 9,  "light", 0, 4, 3, True),  21, False, None, None, 300, 600),
    PilotJob(8,  "J08_P2",          LeafSpecD6(15, 6,  "unsplit", 0, 0, 0, False), 21, False, None, 400, 400, 600),
    PilotJob(9,  "J09_P4",          LeafSpecD6(18, 7,  "light", 0, 5, 0, True),  21, False, None, 400, 400, 600),
    PilotJob(10, "J10_P9_corr",     LeafSpecD6(30, 8,  "light", 0, 5, 1, False), 21, False, None, None, 400, 800),
    PilotJob(11, "J11_P3b_maxcut",  LeafSpecD6(14, 7,  "light", 0, 5, 0, True),  21, False, None, 400, 400, 800),
    PilotJob(12, "J12_P9b_maxcl",   LeafSpecD6(30, 8,  "light", 4, 1, 1, False), 21, False, None, None, 500, 800),
    PilotJob(13, "J13_P3",          LeafSpecD6(16, 7,  "light", 0, 5, 0, True),  21, False, None, 400, 500, 800),
    PilotJob(14, "J14_P5",          LeafSpecD6(20, 7,  "light", 0, 5, 0, True),  21, False, None, None, 500, 800),
    PilotJob(15, "J15_P7",          LeafSpecD6(18, 8,  "light", 0, 5, 1, True),  21, False, None, 400, 500, 1000),
    PilotJob(16, "J16_P6",          LeafSpecD6(16, 8,  "light", 0, 5, 1, True),  21, False, None, 400, 500, 1000),
    PilotJob(17, "J17_P6b_peak",    LeafSpecD6(15, 8,  "light", 0, 5, 1, True),  21, False, None, 400, 600, 1200),
    PilotJob(18, "J18_P8",          LeafSpecD6(19, 8,  "light", 0, 5, 1, True),  21, False, None, None, 600, 1200),
]
