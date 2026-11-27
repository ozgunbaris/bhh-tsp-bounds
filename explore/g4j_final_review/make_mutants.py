import os, shutil, sys
base = "work"
src = open(os.path.join(base, "verified_g4j.py")).read()
L1 = "            t = up(whi[MPX[x, k, 0]] - wlo[MPX[x, k, 1]])"
L2 = "            tot = up(tot + 0.5 * mn)"
L3 = "        d = dn(d - mdeg_hi(wlo, whi))               # joint form: Delta' minus the degree terms of the group"
L4 = "    for x in range(4):\n        mn = np.inf"
L5 = "        if mn > 0.0:\n            tot = up(tot + 0.5 * mn)"
L6 = "_PID = ((-1, 0, 1, 2), (0, -1, 3, 4), (1, 3, -1, 5), (2, 4, 5, -1))"
M = {
 "M1a_round_dn_in_mdeg": [(L1, L1.replace("t = up(", "t = dn(")), (L2, L2.replace("up(", "dn("))],
 "M1b_round_up_after_subtraction": [(L3, L3.replace("dn(", "up("), 2)],
 "M2a_whi_wlo_swapped": [(L1, "            t = up(wlo[MPX[x, k, 0]] - whi[MPX[x, k, 1]])")],
 "M2b_pairs_exchanged": [(L1, "            t = up(whi[MPX[x, k, 1]] - wlo[MPX[x, k, 0]])")],
 "M2c_whi_both": [(L1, "            t = up(whi[MPX[x, k, 0]] - whi[MPX[x, k, 1]])")],
 "M3a_no_half": [(L2, "            tot = up(tot + mn)")],
 "M3b_quarter": [(L2, "            tot = up(tot + 0.25 * mn)")],
 "M4a_point_z_missing": [(L4, "    for x in range(3):\n        mn = np.inf")],
 "M4b_point_o_missing": [(L4, "    for x in range(1, 4):\n        mn = np.inf")],
 "M5_no_clip": [(L5, "        if True:\n            tot = up(tot + 0.5 * mn)")],
 "M6_no_subtraction_rmode1": [(L3, "        pass", 1, 2)],
 "M7_wrong_partner_table": [(L6, "_PID = ((-1, 0, 1, 2), (0, -1, 4, 3), (1, 4, -1, 5), (2, 3, 5, -1))")],
 "M8_min_over_5_pairs": [("        for k in range(6):\n            t = up(", "        for k in range(5):\n            t = up(")],
}
os.makedirs("mutants", exist_ok=True)
for name, reps in M.items():
    s = src
    for rep in reps:
        old, new = rep[0], rep[1]
        cnt = s.count(old)
        if len(rep) == 2:
            assert cnt == 1, (name, cnt); s = s.replace(old, new)
        elif len(rep) == 3:
            assert cnt == rep[2], (name, cnt); s = s.replace(old, new)
        else:  # replace only the occurrence number rep[3]
            assert cnt == 2, (name, cnt)
            i1 = s.find(old); i2 = s.find(old, i1 + 1)
            s = s[:i2] + new + s[i2 + len(old):]
    d = os.path.join("mutants", name)
    os.makedirs(d, exist_ok=True)
    for f in ["verified.py", "verified_ext.py", "verified_union.py", "verified_g4.py", "regress_g4j.py"]:
        shutil.copy(os.path.join(base, f), d)
    open(os.path.join(d, "verified_g4j.py"), "w").write(s)
    print(name)
