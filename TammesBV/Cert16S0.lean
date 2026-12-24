/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Anders Houlberg
-/
module

public import TammesBV.Cert16Data

@[expose] public section

namespace TammesBV

lemma cert16_s_m7 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-7) = true := by decide +kernel
lemma cert16_s_m6 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-6) = true := by decide +kernel
lemma cert16_s_m5 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-5) = true := by decide +kernel
lemma cert16_s_m4 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-4) = true := by decide +kernel
lemma cert16_s_m3 : checkTriSOSSlice cert16.cN cert16.cD ((524288 * cert16.cD ^ 3 * cert16.S_tri ^ 2) / cert16.g_tri) ((3 * cert16.DF ^ 3 * (8 : ℤ) ^ cert16.d) / cert16.g_tri) cert16.kB_tri cert16.n_tri cert16.Phi3_xyz cert16.sos_tri cert16.R_tri (-3) = true := by decide +kernel

end TammesBV

end
