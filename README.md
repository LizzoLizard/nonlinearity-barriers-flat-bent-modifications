# Nonlinearity Barriers for Flat Modifications of Bent Functions

**Author:** Daniel Ayomide Shittu (Rowan University)  
**Zenodo DOI:** [10.5281/zenodo.25400268](https://doi.org/10.5281/zenodo.25400268)  
**Formal verification:** standalone Lean 4.15.0 (`27,911` lines across 6 zero-import proof modules, `63` headline theorems), zero Mathlib, zero `sorry`, zero `native_decide`, zero `set_option`, standard kernel axioms only (`propext`, `Quot.sound`, `Classical.choice`), with a Lake build and comparator-checked `Challenge`/`Solution` pair of 21 headline statements.

## Contents

| Path | What it is |
|---|---|
| `paper/paper.pdf` | Compiled 11-page preprint (PDF). |
| `paper/paper.tex`, `paper/preamble.tex`, `paper/figures.tex` | LaTeX sources and monochrome TikZ figures. |
| `lean/ChallengeDefs.lean` | Trusted zero-import definitions (`Vec`, `walshBool`, `isBalanced`, `isBent`, `hasNonlinearityAtLeast`, `AffineEquiv`, `bentSign`, `isMPlateauedD`). |
| `lean/Challenge.lean` | The 21 headline theorem statements (with `sorry` placeholders). Together with `ChallengeDefs.lean`, this is the entire trusted specification. |
| `lean/Solution.lean` | Bridges `ChallengeDefs.lean` to the six standalone proof modules and proves all 21 statements with zero `sorry`. |
| `lean/config.json`, `lean/check_comparator.sh` | Trust-level-0 Lean comparator check verifying statement equality, transitive definition equality, and standard-axiom-only proofs. |
| `lean/FlatBentRigidity.lean` | `7,580` lines (`26` headline theorems): $m$-, $(m+1)$-, and $(m+d)$-flat rigidity; $K_6$ degree rule & exact $d=2$ Box-Walsh inequality; $n=12$ subspace $8$-flat $\mathrm{nl}(f) \le 2010$. |
| `lean/GeneralRigidityExtensions.lean` | `4,263` lines (`15` headline theorems): all-$d$ balanced $L_1$ bound; $d=3$ subspace $-6$ barrier; all-$d$ & complete $d=2$ Bent Cone; non-subspace $|S_{2^m}| \le 4$ rigidity ($\mathrm{nl}(f) \le 2010$ at $n=12$). |
| `lean/D3AndPlateauedRigidity.lean` | `3,299` lines (`10` headline theorems): arbitrary-rank $d=2$ $m$-plateaued rigidity; $d=3$ non-flat triangle cut & Case 1 closure; general-$d$ $k$-flat and $d$-flat Bent-Cone bounds. |
| `lean/D3BentConeOneThird.lean` | `3,965` lines (`2` headline theorems): unconditional all-degree $d=3$ Bent Cone for $3E \ge S$. |
| `lean/D3BentConeComplete.lean` | `6,389` lines (`2` headline theorems): complete unconditional all-degree, all-$E \ge 0$ $d=3$ Bent Cone and all-$d$ $d$-flat Parseval perturbation. |
| `lean/AllDPlateauedRigidity.lean` | `2,415` lines (`8` headline theorems): uniform $\bmod\,4$ sign-sum congruence and arbitrary-rank non-subspace $m$-plateaued rigidity for all $d \ge 1$ ($-6$ for $d=3$ from $m \ge 9$). |
| `lakefile.toml`, `lean-toolchain` | Lake configuration pinned to Lean `v4.15.0`. |
| `formalization.yaml` | Machine-readable formalization summary ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4). |
| `verify.sh`, `tools/strip_comments.py` | End-to-end reproducible verification script. |
| `.github/workflows/verify.yml` | GitHub Actions CI running `./verify.sh` on Lean `v4.15.0`. |
| `SHA256SUMS.txt`, `lean/SHA256SUMS` | SHA-256 integrity manifests. |

## Main Results

All theorems hold for an **arbitrary** bent function $b : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, an **arbitrary** affine $(m+d)$-flat $A \subset \mathbb{F}_2^{2m}$, and an **arbitrary** balanced modification $f$ agreeing with $b$ outside $A$—without normality, Maiorana--McFarland, or minimal-distance assumptions:

1. **Universal flat rigidity:** Exact Dobbertin rigidity on all $m$-flats; the sharp exponential gap $(2^m - 1)\Delta^2 \ge 2^{2m}$ on all $(m+1)$-flats ($\mathrm{nl}(f) \le 2010$ at $n=12$, $-6$ for all $m \ge 6$); and a general $(m+d)$-flat barrier whenever $3d + 2r + 2 \le m$.
2. **The $K_6$ degree rule and exact $d=2$ Box-Walsh inequality:** Zero-enumeration algebraic proof of $\sum_{a \in \mathbb{F}_2^4} W_p(a)^2 \le 192M^2 + 12\Delta^2$ for balanced $p : \mathbb{F}_2^4 \to [-M, M]$ with $|W_p(a)| \le 4M + \Delta$ ($2\Delta \le M$), strictly outperforming the degree-$2$ Shor+RLT semidefinite relaxation and yielding $\mathrm{nl}(f) \le 2010$ on all subspace $8$-flats at $n = 12$.
3. **All-$d$, arbitrary-rank non-subspace $m$-plateaued rigidity:** Uniform $\bmod\,4$ sign-sum congruence and closed-form quadratic $L_1$ majorization removing the subspace assumption for every $d \ge 1$ ($-6$ from $m \ge 8$ at $d=2$ and $m \ge 9$ at $d=3$), plus unconditional $\mathrm{nl}(f) \le 2010$ on all non-subspace $8$-flats at $n=12$ with $|S_{64}(b, A)| \le 4$.
4. **Universal Bent-Cone theory and unconditional $d=3$ closure:** General-$d$ $k$-flat and $d$-flat Parseval perturbation bounds, complete $d=2$ closure, and unconditional closure of $8 \sum_{u \in B_+} q(u)^2 \le S^2 + 7E^2$ for every bent function $b : \mathbb{F}_2^6 \to \mathbb{F}_2$ of arbitrary algebraic degree and every $E \ge 0$.

## Checking the Formal Proofs

You need Lean 4.15.0 (`elan toolchain install leanprover/lean4:v4.15.0`) and `python3`. Then run:

```sh
./verify.sh
```

Or step by step with Lake:

```sh
lake build
lean/check_comparator.sh
```

The verification checks:
1. `lean --version` is `4.15.0`;
2. SHA-256 checksums of all Lean files in `lean/SHA256SUMS`;
3. zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`, `opaque`) outside comments across `ChallengeDefs.lean`, `Solution.lean`, and all 6 standalone proof files (and zero `import` in the 6 standalone proof files);
4. full `lake build` of all 9 Lean modules;
5. comparator check (`trustLevel := 0`) confirming that `Solution.lean` proves the exact 21 statements in `Challenge.lean` over identical transitive definitions using only `[propext, Quot.sound, Classical.choice]`.

## Building the Paper

```sh
cd paper && tectonic paper.tex
```

## License

- Paper (`paper/`): CC BY 4.0.
- Code (Lean proofs, Lake/comparator configuration, and verification scripts): MIT (see `LICENSE`).
