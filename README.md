# Sharpened All-Coupling 3D $U(1)$ Wilson String-Tension Bound and $K_* = 14.60$ Section-5 Peierls Reduction (`PC-141` / `YM-B18`)

**Author:** Bo Chen (University of Hong Kong)  
**Target:** OpenRSI Physics Commons `PC-141` (`PC-000141`, *Yang–Mills existence and mass gap*) — Roadmap Node `YM-B18` (*3D $U(1)$ Wilson-action confinement at every coupling*)

## Overview of Main Results

This repository resolves the Section-5 Peierls Debye-multiplier bottleneck ($m = 6$, $K_* = 377.38$) in Tejasvi Singh Tomar's all-coupling 3D $U(1)$ Wilson-action confinement theorem (`arXiv:2611.38488v1`, Zenodo `23749879` & `24628711`; Physics Commons Issues `#4338` and `#7343`), reducing the multiplier down to the physical three-dimensional Debye-volume percolation value $m = 3/2$ and collapsing the threshold $K_*$ by more than $25.84\times$:

1. **Theorem 1 (`YMB18.peierls_parts_max`, $m = 6 \to 3$, $K_* : 377.38 \to 53.76$):** Choosing the animal generating weight $x = 1/(2\max(2V, ed))$ instead of $1/(8eVd)$ decouples the root neighborhood volume $V$ from the animal step degree $d$ while preserving the root prefactor $2^{|I|}$. The drop-in Peierls rate becomes $\varepsilon_{\max} = 2\max(2V, ed)q \le \frac{1}{2}\varepsilon_{\mathrm{Tomar}}$, halving the spatial Debye threshold from $6\pi^2 v_{\mathrm{Cb}}(0) < 14.9662$ to $3\pi^2 v_{\mathrm{Cb}}(0) < 7.4831$ ($K_*^{\mathrm{root}} \in [53.7562, 53.7565]$).
2. **Theorem 2 (`YMB18.peierls_parts_plaquette`, $m = 3 \to 3/2$, $K_* : 53.76 \to 14.60$):** Every fine plaquette in $\mathbb{Z}^3$ bounds at most two fine 3-cubes, giving coarse face multiplicity $\mu_{\max} \le 2$ (`card_sites_of_common_plaq_le_two`) and coarse overlap $\ell^\infty$-distance $r_{\mathrm{ov}} = 1$ (`distInf_le_one_of_common_plaq`). Because $r' = 2R_* + 2 \ge 2 \ge 1$, projecting each coarse $r'$-component $P$ onto chosen witness fine plaquettes $F_P \subseteq D$ yields pairwise disjoint connected sets on `plaqGraph` of degree at most $2 F_{\max}(2r' + 1)^3$ ($F_{\max} = 24$ at $r_0 = 1$) with $|P| \le 2|F_P|$ and exact Bernoulli rate $\delta^1$. Applying Theorem 1 at threshold $u_0 / 2$ yields the drop-in rate
   $$\varepsilon_{\mathrm{sharp}} = \sqrt{4 F_{\max}\max\bigl(V,\, e(2r' + 1)^3\bigr)} \cdot \delta^{1/2},$$
   reaching the physical 3D Debye-volume threshold $\frac{3}{2}\pi^2 v_{\mathrm{Cb}}(0) < 3.7416$ and collapsing $K_*$ to **$14.60$** ($K_*^{\mathrm{root}} \in [14.5902, 14.5905]$; exact reduction ratio $377.38 / 14.60 = 18869 / 730 > 25.8479$).
3. **Theorems 3–5 (`YMB18.root_m3_2_mem`, `YMB18.eventually_log_epsSharp_le`, `YMB18.sigma_explicit_gain_ratio`, `YMB18.binding_margin_collapse`):**
   - Certifies $\ln \varepsilon_{\mathrm{sharp}} \to -\infty$ and $\eta_T^{\mathrm{sharp}} \to 0$ as $\beta \to \infty$ for every $K > 14.60$.
   - Improves the explicit weak-coupling string-tension lower bound by a factor exceeding **$5 \exp(904.9039\,\beta)$** for every $\beta > 0$ (reducing the asymptotic exponential mass-gap decay slope from $941.3216$ to $36.4177$).
   - Reduces the Section-5 intermediate-coupling binding Villain scale $\tau_{\mathrm{bind}}$ by **$> 261\times$** at $K = 30$ versus $K = 378$ (and **$> 1514\times$** at fixed $K = 378$).

## Package Contents

- `PROOF.md` — Complete self-contained mathematical proof and theorem-correspondence table.
- `paper.tex`, `paper.pdf` (mirrored at `paper/main.tex`, `paper/main.pdf`) — Publication manuscript compiled with deterministic PDF metadata hygiene.
- `YMB18.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Standalone Lean `v4.35.0` + Mathlib `v4.35.0` formalization (`2,281` lines, `-DwarningAsError=true`, standard kernel axioms `[propext, Classical.choice, Quot.sound]` only).
- `lean_verification.log` — Build and `#print axioms` output log for `YMB18.lean`.
- `verify_ymb18.py`, `check_output.txt` — Pure Python 3 standard-library exact `fractions.Fraction` verification script (`< 2s`, zero floating-point operations, 5 certificate suites + 7 deterministic negative tamper controls) and byte-identical reference output.
- `AI_TRAJECTORY.md`, `trace/session_trace.jsonl` — Sanitized chronological AI trajectory (`194` events, `2026-12-25T08:41:04Z` to `2026-12-25T09:43:16Z`).
- `CITATION.cff`, `SHA256SUMS` — Citation metadata and SHA-256 file checksums.

## Reproduction Commands

### 1. Exact Rational Certificate Suite (Python 3 Standard Library Only)

```bash
python3 -I -B -W error verify_ymb18.py | diff -u check_output.txt -
```

### 2. Formal Verification in Lean 4.35.0

```bash
lake exe cache get
lake build YMB18
```

### 3. Checksum Validation

```bash
shasum -a 256 -c SHA256SUMS
```
