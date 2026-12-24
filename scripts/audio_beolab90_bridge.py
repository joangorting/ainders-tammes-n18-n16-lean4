#!/usr/bin/env python3
"""Compute exact acoustic engineering consequences of our machine-checked Tammes N=18 bound
(cos theta > 643/1000, theta < 49.985 deg < 50 deg) for 18-driver spherical loudspeaker arrays
(motivated in driver count by Bang & Olufsen's 18-driver Beolab 90; no corporate endorsement implied)
and link to our unrefereed companion 18-driver directivity-WNG ceilings (10.5281/zenodo.25543971).
"""

import json
import math
import sys

C_SOUND = 343.0  # m/s at 20 deg C

# Exact machine-checked Tammes N=18 bounds (TammesBV.tammes18_upper_bound_cos / _deg)
C_CERT = 643.0 / 1000.0
THETA_UPPER_EXACT_DEG = math.degrees(math.acos(C_CERT))  # 49.984113... deg
THETA_UPPER_LEAN_DEG = 49.985  # strictly certified in Lean 4
THETA_LOWER_TG_DEG = 49.5566547684  # Tarnai-Gaspar (1983) constructive lower bound (floor at 6 dec: 49.556654)

# Companion machine-checked Tammes N=16 bounds (TammesBV.tammes16_upper_bound_cos / _deg)
C16_CERT = 3.0 / 5.0
THETA16_UPPER_EXACT_DEG = math.degrees(math.acos(C16_CERT))  # 53.130102... deg
THETA16_UPPER_LEAN_DEG = 53.131
THETA16_LOWER_KNOWN_DEG = 52.2443957527  # best-known constructive lower bound (floor at 6 dec: 52.244395)


def ceil_dec(x: float, n: int) -> float:
    s = 10 ** n
    return math.ceil(x * s) / s


def floor_dec(x: float, n: int) -> float:
    s = 10 ** n
    return math.floor(x * s) / s


def compute_bridge():
    th_up_rad = math.radians(THETA_UPPER_LEAN_DEG)
    th_ex_rad = math.radians(THETA_UPPER_EXACT_DEG)
    th_lo_rad = math.radians(THETA_LOWER_TG_DEG)

    # Exact Euclidean chord ceiling directly from cos theta > 643/1000:
    # d_min / R = sqrt(2 * (1 - cos theta)) < sqrt(0.714) = 0.8449852...
    chord_cos_up = math.sqrt(2.0 * (1.0 - C_CERT))
    chord_lo = 2.0 * math.sin(th_lo_rad / 2.0)  # 0.838217...

    # Inscribed spherical-cap aperture radius r_cap / R = sqrt((1 - cos theta)/2) < 0.422493
    # Flat tangent-plane discs touch at R * tan(theta/2) < 0.466139 R.
    r_cap_cos_up = math.sqrt((1.0 - C_CERT) / 2.0)
    r_tan_cos_up = math.tan(th_ex_rad / 2.0)

    # Spherical cap packing density eta_18 = 9 * (1 - sqrt((1 + cos theta)/2))
    eta_cos_up = 9.0 * (1.0 - math.sqrt((1.0 + C_CERT) / 2.0))
    eta_lo = 18.0 * (1.0 - math.cos(th_lo_rad / 2.0)) / 2.0  # 0.828575...

    # Closest-pair half-wavelength electrical aperture lower bound:
    # Because every 18-driver spherical layout with distinct centers (d_min > 0) has a pair with d_min/R < sqrt(0.714),
    # that tightest pair reaches d_min = lambda/2 at ka_chord = pi / (d_min/R) > 3.717926.
    # (For an optimal layout, theta_min in [49.556654, 49.984114] deg pins d_min/R in [0.83821, 0.84499].)
    ka_halfwave_chord_lb = math.pi / chord_cos_up
    ka_halfwave_geo_lb_lean = math.pi / th_up_rad
    ka_halfwave_geo_lb_exact = math.pi / th_ex_rad

    radii_table = []
    for R_m in [0.15, 0.25, 0.30, 0.35]:
        d_max_m = chord_cos_up * R_m
        f_ka1 = 1.0 * C_SOUND / (2.0 * math.pi * R_m)
        f_ka2 = 2.0 * C_SOUND / (2.0 * math.pi * R_m)
        f_ka4 = 4.0 * C_SOUND / (2.0 * math.pi * R_m)
        f_halfwave_lb = C_SOUND / (2.0 * d_max_m)
        radii_table.append({
            "R_m": R_m,
            "max_min_chord_m_approx6": round(d_max_m, 6),
            "max_min_chord_cm_ceil": ceil_dec(d_max_m * 100.0, 2),
            "f_ka1_Hz": round(f_ka1, 1),
            "f_ka2_Hz": round(f_ka2, 1),
            "f_ka4_Hz": round(f_ka4, 1),
            "f_halfwave_chord_lb_Hz_floor": floor_dec(f_halfwave_lb, 1),
        })

    # Companion unrefereed 18-driver directivity-WNG ceilings (10.5281/zenodo.25543971, gamma_0 = 4 => WNG >= 6.02 dB;
    # exact-rational SDP ceilings reported alongside conditional Lean ceiling at ka=2 open; isotropic mean is 10*log10(mean DF) over 100 steering directions)
    companion_18driver = [
        {"regime": "open_180_ka1_N18_g4", "baffle": "Open", "ka": 1, "DI_ceiling_exact_rat_dB": 9.0083, "DI_single_axis_dB": 9.0007, "DI_tammes18_mean_100dir_dB": 8.227, "gap_to_certified_ceiling_dB": 0.78, "gap_single_axis_to_mean_dB": 0.774},
        {"regime": "open_180_ka2_N18_g4", "baffle": "Open", "ka": 2, "DI_ceiling_exact_rat_dB": 12.2051, "DI_ceiling_lean_cond_dB": 12.2060, "DI_single_axis_dB": 12.1836, "DI_tammes18_mean_100dir_dB": 11.855, "gap_to_certified_ceiling_dB": 0.35, "gap_single_axis_to_mean_dB": 0.329},
        {"regime": "rigid_180_ka2_N18_g4", "baffle": "Rigid", "ka": 2, "DI_ceiling_exact_rat_dB": 13.3947, "DI_single_axis_dB": 13.3781, "DI_tammes18_mean_100dir_dB": 12.489, "gap_to_certified_ceiling_dB": 0.91, "gap_single_axis_to_mean_dB": 0.889},
        {"regime": "open_180_ka4_N18_g4", "baffle": "Open", "ka": 4, "DI_ceiling_exact_rat_dB": 16.4446, "DI_single_axis_dB": 16.0902, "DI_tammes18_mean_100dir_dB": 12.554, "gap_to_certified_ceiling_dB": 3.89, "gap_single_axis_to_mean_dB": 3.536},
    ]

    out = {
        "tammes_18": {
            "c_cert_exact": "643/1000",
            "theta_upper_arccos_deg_approx6": round(THETA_UPPER_EXACT_DEG, 6),
            "theta_upper_lean_deg": THETA_UPPER_LEAN_DEG,
            "theta_lower_tg_deg_floor6": floor_dec(THETA_LOWER_TG_DEG, 6),
            "bracket_width_exact_deg_ceil": ceil_dec(THETA_UPPER_EXACT_DEG - THETA_LOWER_TG_DEG, 4),
            "relative_bracket_exact_pct_ceil": ceil_dec(100.0 * (THETA_UPPER_EXACT_DEG - THETA_LOWER_TG_DEG) / THETA_LOWER_TG_DEG, 3),
            "bracket_width_lean_deg_ceil": ceil_dec(THETA_UPPER_LEAN_DEG - THETA_LOWER_TG_DEG, 4),
            "relative_bracket_lean_pct_ceil": ceil_dec(100.0 * (THETA_UPPER_LEAN_DEG - THETA_LOWER_TG_DEG) / THETA_LOWER_TG_DEG, 3),
            "chord_over_R_upper_ceil5": ceil_dec(chord_cos_up, 5),
            "chord_over_R_lower_floor5": floor_dec(chord_lo, 5),
            "max_inscribed_cap_radius_over_R_ceil5": ceil_dec(r_cap_cos_up, 5),
            "max_tangent_disc_radius_over_R_ceil5": ceil_dec(r_tan_cos_up, 5),
            "cap_packing_density_upper_pct_ceil3": ceil_dec(100.0 * eta_cos_up, 3),
            "cap_packing_density_lower_pct_floor3": floor_dec(100.0 * eta_lo, 3),
            "ka_halfwave_chord_lb_floor4": floor_dec(ka_halfwave_chord_lb, 4),
            "ka_halfwave_geo_lb_lean_floor4": floor_dec(ka_halfwave_geo_lb_lean, 4),
            "ka_halfwave_geo_lb_exact_floor4": floor_dec(ka_halfwave_geo_lb_exact, 4),
            "sh_order_dim_count_max_L": 3,
            "companion_layout_theta_min_deg": 49.42,
            "companion_layout_chord_over_R": round(2.0 * math.sin(math.radians(49.42) / 2.0), 6),
            "companion_layout_ka_chord": round(math.pi / (2.0 * math.sin(math.radians(49.42) / 2.0)), 4),
        },
        "tammes_16": {
            "c_cert_exact": "3/5",
            "theta_upper_arccos_deg_approx6": round(THETA16_UPPER_EXACT_DEG, 6),
            "theta_upper_lean_deg": THETA16_UPPER_LEAN_DEG,
            "theta_lower_known_deg_floor6": floor_dec(THETA16_LOWER_KNOWN_DEG, 6),
            "bracket_width_exact_deg_ceil": ceil_dec(THETA16_UPPER_EXACT_DEG - THETA16_LOWER_KNOWN_DEG, 4),
            "relative_bracket_exact_pct_ceil": ceil_dec(100.0 * (THETA16_UPPER_EXACT_DEG - THETA16_LOWER_KNOWN_DEG) / THETA16_LOWER_KNOWN_DEG, 3),
            "bracket_width_lean_deg_ceil": ceil_dec(THETA16_UPPER_LEAN_DEG - THETA16_LOWER_KNOWN_DEG, 4),
            "relative_bracket_lean_pct_ceil": ceil_dec(100.0 * (THETA16_UPPER_LEAN_DEG - THETA16_LOWER_KNOWN_DEG) / THETA16_LOWER_KNOWN_DEG, 3),
        },
        "physical_radii": radii_table,
        "companion_18driver_ceilings": companion_18driver,
    }
    print(json.dumps(out, indent=2))
    if len(sys.argv) > 1:
        with open(sys.argv[1], "w") as f:
            json.dump(out, f, indent=2)


if __name__ == "__main__":
    compute_bridge()
