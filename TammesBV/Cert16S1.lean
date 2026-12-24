/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert16Data

@[expose] public section

namespace TammesBV

lemma cert16_s_m2 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-2) = true := by decide +kernel
lemma cert16_s_m1 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-1) = true := by decide +kernel
lemma cert16_s_0  : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri 0    = true := by decide +kernel
lemma cert16_s_p1 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri 1    = true := by decide +kernel
lemma cert16_s_p2 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri 2    = true := by decide +kernel

end TammesBV

end
